"""Typeset the eight-page Chinese article with ReportLab and Windows fonts."""
from pathlib import Path
import os
import re
from functools import lru_cache

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

base = Path(__file__).resolve().parent
out = base.parent / "output" / "pdf" / "Zoo-Rules-Lean4.pdf"
out.parent.mkdir(parents=True, exist_ok=True)
fonts = Path(os.environ.get("ZOO_FONTS", "C:/Windows/Fonts"))
for label, file in {"Song": "simsun.ttc", "Hei": "simhei.ttf", "Kai": "simkai.ttf",
                    "Roman": "georgia.ttf", "Bold": "georgiab.ttf",
                    "Mono": "consola.ttf", "Math": "cambria.ttc"}.items():
    pdfmetrics.registerFont(TTFont(label, str(fonts / file)))

W, H = A4
L = 53
R = W - L
width = R - L
ink, green = "#162D30", "#006455"
muted, red = "#496469", "#9B402A"
linecolor, mist, pale = "#BDD0CC", "#EAF3F0", "#F3F6F5"
links = [
    "https://rule-wiki.wikidot.com/zoo-rule",
    "https://rule-wiki.wikidot.com/old:zoo",
    "https://doi.org/10.1023/A:1017599526096",
    "https://lmcs.episciences.org/1094",
    "https://doi.org/10.1017/9781009500678",
]
repo = "https://github.com/fengzian0116/zoo-rules-lean"
text = (base / "paper.md").read_text(encoding="utf8")
pages = text.split("<!-- page -->")
os.environ.setdefault("SOURCE_DATE_EPOCH", "1797033600")
pdf = Canvas(str(out), pagesize=A4, invariant=1)
pdf.setTitle("听见吼声之后，还要数到四吗？")
pdf.setAuthor("fengzian0116")
pdf.setSubject("动物园规则怪谈的规范冲突与有条件逃生策略")
pdf.setCreator("ReportLab / Zoo Rules Lean 4")


def rect(x, y, w, h, color):
    pdf.setFillColor(HexColor(color))
    pdf.rect(x, H - y - h, w, h, fill=1, stroke=0)


def segment(x1, y1, x2, y2, color=linecolor, thickness=.6):
    pdf.setStrokeColor(HexColor(color))
    pdf.setLineWidth(thickness)
    pdf.line(x1, H-y1, x2, H-y2)


@lru_cache(None)
def face(ch, cn, west):
    choices = (west, cn, "Math") if ord(ch) < 256 else (cn, "Math", west)
    for font in choices:
        if ord(ch) in pdfmetrics.getFont(font).face.charWidths:
            return font
    raise ValueError(f"Missing glyph for {ch!r}")


def runs(s, cn="Song", west="Roman"):
    font = None
    seq = ""
    for ch in s:
        current = face(ch, cn, west)
        if current != font and seq:
            yield font, seq
            seq = ""
        font = current
        seq += ch
    if seq:
        yield font, seq


def sw(s, size, cn="Song", west="Roman"):
    return sum(pdfmetrics.stringWidth(t, font, size) for font, t in runs(s, cn, west))


def put(x, y, s, size=10, color=ink, cn="Song", west="Roman", align="left"):
    if align != "left":
        x -= sw(s, size, cn, west) / (2 if align == "center" else 1)
    pdf.setFillColor(HexColor(color))
    for font, t in runs(s, cn, west):
        pdf.setFont(font, size)
        pdf.drawString(x, H-y, t)
        x += pdfmetrics.stringWidth(t, font, size)


def wrap(s, maxw, size, cn="Song", west="Roman"):
    result = []
    cur = ""
    length = 0
    for part in re.findall(r"[a-zA-Z0-9_:/\-.]+|\[\d+\]|.", s):
        w = sw(part, size, cn, west)
        if length + w > maxw and cur:
            if part in "，。；！？、：）”》．”】,.?;":
                cur += part
                part = ""
            carry = cur[-1] if cur[-1] in "“（《【" else ""
            result.append(cur[:-1].rstrip() if carry else cur.rstrip())
            cur = carry
        cur = (cur + part).lstrip()
        length = sw(cur, size, cn, west)
    if cur:
        result.append(cur)
    return result


def heading(n):
    put(L, 34, "动物园规则怪谈   /   形式化研究", 9.4, green, "Hei", "Bold")
    put(R, 34, "LEAN 4     /     2026.12", 9, muted, west="Mono", align="right")
    segment(L, 45, R, 45)
    segment(L, H-45, R, H-45)
    put(L, H-27, "fengzian0116   /   zoo-rules-lean", 8.8, muted, west="Mono")
    pdf.linkURL(repo, (L, 20, L+165, 38), relative=0)
    put(R, H-27, f"{n:02}   /   {len(pages):02}", 9.5, green, west="Mono", align="right")


def flow(y):
    labels = ["找店", "报信", "随行", "等候", "超数", "四头", "会合", "园外"]
    step = width/8
    for j, label in enumerate(labels):
        x = L + step*j
        rect(x+1, y+20, step-12, 32, green if j in (0, 7) else ("#F9E9DF" if j == 4 else mist))
        c = "#FFFFFF" if j in (0, 7) else (red if j == 4 else ink)
        put(x+(step-10)/2, y+40, label, 11.3, c, "Hei", align="center")
        put(x+(step-10)/2, y+65, str(7-j), 8.5, muted, west="Mono", align="center")
        if j < 7:
            segment(x+step-10, y+36, x+step, y+36, green, .95)
            segment(x+step-3, y+33, x+step, y+36, green, .95)
            segment(x+step-3, y+39, x+step, y+36, green, .95)
    x = L+step*3.5-5
    x2 = x+2*step
    segment(x,y+19,x,y+5,green)
    segment(x,y+5,x2,y+5,green)
    segment(x2,y+5,x2,y+19,green)
    segment(x2-3,y+15,x2,y+19,green)
    segment(x2+3,y+15,x2,y+19,green)


def layout(page, n, factor, draw):
    y = 64
    body = (11.7 if n != 8 else 11.1)*factor
    parts = [b.strip() for b in page.strip().split("\n\n")]
    for idx, s in enumerate(parts):
        if s.startswith("# "):
            title = s[2:]
            if draw:
                pdf.bookmarkPage(f"p{n}")
                pdf.addOutlineEntry(title, f"p{n}")
                if n == 1:
                    rect(L, y+6, 30, 3, red)
                put(L, y+(52 if n==1 else 24), title, 27 if n==1 else 21.5, ink, "Hei")
            y += 66 if n==1 else 40
        elif s.startswith("## "):
            if draw:
                put(L,y+18,s[3:],14.8,green,"Hei","Bold")
            y += 30*factor
        elif s.startswith("**"):
            title = s.replace("**", "")
            size = 15.2 if idx==1 else 10.7
            if draw:
                put(L, y+size, title, size, green, "Hei")
            y += size+12
        elif n==1 and s.startswith("fengzian"):
            if draw:
                put(L,y+11,s,10.2,muted,"Hei","Mono")
            y += 32
        elif s.startswith("|"):
            rows = [list(map(str.strip, r.strip("|").split("|"))) for r in s.splitlines() if "---" not in r]
            widths = {2:[.39,.25,.18,.18],4:[.15,.15,.21,.49],
                      5:[.22,.28,.50],6:[.23,.30,.47]}[n]
            size = (10.1 if n==4 else 10.6)*factor
            for i, row in enumerate(rows):
                h = (22.5 if n!=4 else 20.5)*factor
                if draw:
                    rect(L,y,width,h,green if i==0 else (pale if i%2 else "#FFFFFF"))
                    x = L
                    for cell,w in zip(row,widths):
                        cn = "Hei" if i==0 else "Song"
                        style = "Mono" if i and n==4 else "Roman"
                        sz = min(size, size*(width*w-9)/max(1,sw(cell,size,cn,style)))
                        if sz < 8.1:
                            raise ValueError((cell,sz))
                        put(x+5,y+h*.68,cell,sz,"#FFFFFF" if i==0 else ink,cn,style)
                        x += width*w
                y += h
            if draw:
                segment(L,y,R,y)
            y += 9*factor
        elif s.startswith("```mermaid"):
            if draw:
                flow(y)
            y += 74
        else:
            quote, note = s.startswith("> "), s.startswith("*")
            ref = n==8 and re.match(r"^\[(\d)\]", s)
            size = (9.1*factor if ref else (9.6*factor if note else body))
            cn = "Hei" if quote else ("Kai" if note else "Song")
            leading = size*(1.50 if ref or note else 1.69)
            indent = 13 if quote else 0
            content = s.removeprefix("> ").strip("*")
            content = re.sub(r"\[([^\]]+)\]\(https?://[^)]+\)",r"\1",content)
            lines = wrap(content,width-2*indent-3,size,cn)
            start = y
            if quote:
                if draw:
                    rect(L,y,width,len(lines)*leading+16,mist)
                    rect(L,y,2.6,len(lines)*leading+16,green)
                y += 8
            for row in lines:
                if draw:
                    put(L+indent, y+size, row,size,green if quote else (muted if note else ink),cn)
                y += leading
            if draw and ref:
                pdf.linkURL(links[int(ref[1])-1], (L,H-y,R,H-start),relative=0)
            if draw and "CC BY-SA" in s:
                pdf.linkURL("https://creativecommons.org/licenses/by-sa/3.0/",(L,H-y,R,H-start),relative=0)
            y += (17 if quote else (5 if ref else 10))*factor
    return y


for n, page in enumerate(pages,1):
    size = 1.06
    while layout(page,n,size,False)>H-57 and size>.84:
        size -= .01
    height = layout(page,n,size,False)
    if height > H-52:
        raise ValueError((n, height))
    heading(n)
    layout(page,n,size,True)
    print(n, round(size,2), round(height,1))
    pdf.showPage()
pdf.save()
