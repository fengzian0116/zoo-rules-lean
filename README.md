# 用纯数学破解《动物园规则怪谈》｜怎样才能活着出园？

[中文论文 PDF](output/pdf/Zoo-Rules-Lean4.pdf) · [English paper PDF](output/pdf/Zoo-Rules-Lean4-EN.pdf) · [LaTeX 源码](paper/) · [生路证明](Zoo/Rescue.lean) · [路线图](paper/paper.md) · [逐条核对中文守则](catalogue)

从兔区脱身，却迷了路，还和同伴走散了。**现在要做的是借蓝衣员工的帮助走出动物园。** 我们用 Lean 4 检查每一步，连同那条最容易漏掉的要求——会合后仍要警惕失散过的同伴。

## 哪条路能走通

这条路适用于已经违反前九条守则之一、迷路且与同伴失散的游客。我们选择相信游客守则。假如你在兔区听到了异常笑声，离开兔区前先撕下地图上的虚线条，握在手里。证明从你已握住纸条时开始。

1. 用少于十五分钟找到最近的饮料店，向蓝衣售货员说明情况。忽略黑衣搭话。
2. 随蓝衣经工作通道前往狮区，在假山后等候。超过四头就报告并继续等。
3. **确认恰好四头、全部齐吼、接应者仍是蓝衣**，再离开狮区。会合后仍警惕曾失散的同伴，立即出园，出园前握紧纸条。

这里“恰好四头”是本文提出的修订条件。我们把“恢复四头”理解成解除等待。如果将“四头以上”读成至少四头，并让禁令当步生效，Lean 还证明了此时四头也不能走。

这条路线要求观察可靠、按时到店、蓝衣实际响应、通道与出口可用，且救援转移能够保全生命。论文将它们列为假设。模型允许环境决定进入下一阶段的时机，游客的动作接受合规检查。

| 环境承诺 | 从求助开始的结论 | 证明 |
| --- | --- | --- |
| 两处额外等待总共至多 `b` 轮 | 最坏恰好 `7 + b` 步，步数不等于分钟 | [escape、optimal](Zoo/Rescue.lean) |
| 两处等待都终会结束 | 必能离园，无法给所有路径一个统一上界 | [exit_iff_fair、no_uniform_fair_bound](Zoo/Fair.lean) |
| 允许无限拖延 | 存在每一步都合规、却永远困在假山后的轨迹 | [infinite_counterexample](Zoo/Rescue.lean) |

## 听见吼声，为什么还不能走？

假山外有五头白狮，接着只剩三头，三头都在吼。蓝衣员工来接你了。按 V10 的一种读法，现在所有白狮都已吼叫，应该跟着走。可 V11 要你等到数量恢复为四头。两条命令同时生效，无论走还是留都会违反其中一条。原作没有说五头真的会变成三头。我们用这个反例说明，单凭吼声不足以决定下一步。

## 九份文件里还有哪些漏洞

- **海洋馆门口**　A01 要求入馆，N04 禁入空馆，I01 禁入有人之馆。若三条同时生效，提前打听里面有没有人也无济于事。[三条指令的冲突与逐条删除见证](Zoo/Conflicts.lean)
- **兔区**　已按地图行动、读过门告且须持条时，A05 要把票条喂给兔子，同时违反 V08 禁喂和 V09 持条义务。在固定场景的这三条里，若只撤一条，只能撤 A05。[rabbit_repair](Zoo/Conflicts.lean)
- **入馆时刻**　按严格不等号、整数分钟、无人接待且当场读完计算，16:00 与 16:01 不受两条时长限制。两端均含等号时空档消失。入馆许可需单独判断。[strict_gap、inclusive_no_gap](Zoo/Clock.lean)
- **全部动作要求**　合并不同来源检查，命中 14 个有向冲突，涉及 13 对编号。另有 2 对同名主张相反。若只许整条撤去，至少撤 6 个不同编号才能让每种布尔观察都有合规计划。这个数衡量编码里的冲突，不能据此决定该相信哪张告示。[冲突表](Zoo/Scan.lean) · [最少删除证明](Zoo/Repair.lean)

## 重放证明

项目使用 [Lean 4](https://lean-lang.org/) 的标准库，`lean-toolchain` 锁定 4.36.0。安装带有 Lake 的 Lean 工具链后，在仓库根目录运行以下命令。Lean 构建不需要 Python 或 Mathlib。

```sh
lake env lean --version
lake build
lake exe audit
lake exe audit V10 V11
lake env lean tools/Check.lean
```

`lake build` 检查证明。无参数的 `audit` 输出全部冲突、相反主张、一组最小删除方案，以及八个救援阶段的动作。带参数时按编号前缀显示具体分支。最后一条命令列出 33 项核心结果的公理依赖。

### 核对文本与编码

| 文件 | 覆盖的来源 |
| --- | --- |
| [visitors.txt](catalogue/visitors.txt) | V 游客守则、A 门口告示、I 馆内告示 |
| [staff.txt](catalogue/staff.txt) | B 动物园员工、R 海洋馆员工、D 园长文件 |
| [notes.txt](catalogue/notes.txt) | N 拾到的纸条、S 保安便签、H 客房遗纸 |

九份正文共 97 个编号，另记门口序言 A00，共 182 行。每行八列，用 `|` 分隔。

```text
编号 | 角色 | 触发条件 | 必须 | 禁止 | 许可 | 来源陈述 | 中文释义
```

同一格内空格分隔，条件取合取，`!` 表示否定。同一个编号可有多个分支。S 组面向三种员工角色。许可不会自动成为义务，来源陈述也不会自动成为环境事实。每一行都经过可触发和单独可满足检查。见 [语义与覆盖证明](Zoo/Semantics.lean)、[共同触发与完备性证明](Zoo/Joint.lean)、[游客规则修订](Zoo/Protocol.lean)。

Python 3.10 及以上可核对数据。改动中文表后，去掉 `--check` 重新生成 [Zoo/Data.lean](Zoo/Data.lean)，再运行 `lake build`。

```sh
python tools/catalogue.py --check
```

每个编号都进入单次决策分析。时间和轨迹细化覆盖饮料店期限、入馆时长、白狮计数及救援路径。周期排班等事项保留为动作要求。自然语言的解释、哪些观测可能同时发生、哪一方说真话，仍需读者审定。

### 用 LaTeX 编译中英文论文

在根目录用 [Tectonic](https://tectonic-typesetting.github.io/) 编译。首次运行会下载所需的宏包和 Fandol 中文字体。两篇论文分别从 [中文正文](paper/body.tex) 和 [英文正文](paper/english.tex) 读取内容。

```sh
tectonic --outdir output/pdf paper/Zoo-Rules-Lean4.tex
tectonic --outdir output/pdf paper/Zoo-Rules-Lean4-EN.tex
```

## 文本来源

原作署名为十六椰子（A 岛 phKeaLx），No.44880434。采用[规则怪谈档案馆《动物园规则怪谈》](https://rule-wiki.wikidot.com/zoo-rule)第 37 版（2025-08-12），另参照[早期单帖](https://rule-wiki.wikidot.com/old:zoo)辨识版本。作者留言和问答单独参考。论文与规则表重新组织并分析原文，按 [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/) 分享。研究与写作由 Codex 辅助。

## 用纯数学破解规则怪谈

| 项目 | 要找的生路 |
| --- | --- |
| [动物园规则怪谈](https://github.com/fengzian0116/zoo-rules-lean) | 怎样才能活着出园？ |
| [妈妈留的纸条](https://github.com/fengzian0116/mothers-note-lean) | 怎样独自在家活过三十天？ |
| [大洛山登山健身步道](https://github.com/fengzian0116/luo-mountain-lean) | 第 61 分钟，该不该越过黄线？ |
| [流光玻璃厂规则怪谈](https://github.com/fengzian0116/glass-factory-lean) | 怎样在五分钟内逃出车间？ |
| [电梯生存须知](https://github.com/fengzian0116/elevator-rules-lean) | 按下哪一层，才能活着回到地面？ |
| [雪山小屋](https://github.com/fengzian0116/snow-cabin-lean) | 守在炉火旁，能活到救援来吗？ |

选篇参考[规则怪谈档案馆高分页面](https://rule-wiki.wikidot.com/highest-rated-pages)。六篇论文均为独立研究稿，研究与写作由 Codex 辅助。
