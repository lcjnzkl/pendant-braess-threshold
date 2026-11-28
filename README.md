# 给星形图加多少条边，随机游走才可能变快？

**Sharp thresholds for Braess sets on pendant twins** · Luke6B · 研究预印本 v0.2 · 2026-11-28 · 未经同行评审

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24625827.svg)](https://doi.org/10.5281/zenodo.24625827)

**答案：有 $k$ 片叶子时，恰好是 $k-1$ 条。** 这里的“快”有确切含义：从任意起点出发，按图的平稳分布抽取终点，看走到它平均需要多少步（Kemeny 常数）。加边前后分别用各自的平稳分布，不是把同一对起终点的最短路拿来比。

例如，给一张有 100 片叶子的星形图加边。在叶子之间同时加 1 到 98 条，**不论怎么连**，平均步数都严格增加。到了 99 条，选一片叶子，把它连到另外 99 片，平均步数就严格减少。并非每一种 99 条边的连法都必须改善。

**正文：** [五页英文论文 PDF](paper.pdf) · [可编辑 Typst 稿](paper.typ)  
**查新与审稿风险：** [中文研究记录](DEEP_RESEARCH_prior-art.md)  
**精确计算：** [核验脚本](verify.py) · [本次完整输出](verification.json)  
**Lean 4 形式化（零 sorry）：** [入口](lean/PendantBraess.lean) · [Grounded](lean/PendantBraess/Grounded.lean) · [DegreeBound](lean/PendantBraess/DegreeBound.lean) · [Thresholds](lean/PendantBraess/Thresholds.lean)

## 更一般的定理

任选一个有 $m$ 条边的连通原图 $H$，在其中一个顶点 $v$ 上新挂 $k\ge2$ 片叶子。$m$ **不含**这 $k$ 条新挂边。现在只在这些叶子之间一次性加边，先考虑所有边权都是 1 的情况：

| 保证的范围 | 对每个原图、每种允许的加法都严格变慢，当且仅当 |
|---|---|
| 任意非空加边集合 | $4m>k+1$ |
| 恰加 $\ell$ 条，$1\le\ell\le k-1$ | $4(m+k-\ell-1)>3$ |

这是对**所有**原图和连法的保证，不是说低于门槛每个例子都会变快。在第一条的临界点，唯一不变的构型是：原图为以 $v$ 为中心的星形，新增边把叶子连成完全图。例如 $k=7$，在这种构型中，$m=1,2,3$ 的常数变化依次为 $-21/116,\,0,\,21/124$。

正文还允许原图有任意正电导，总和记为 $m$；挂边保持单位电导；每条新加边具有**相同**电导 $w>0$。两个条件分别变为 $w(4m-k+2)>3$ 与 $4w(m+k-\ell-1)>3$。没有把这个结论外推到每条新增边权重都不同的情形。

## 证明和实验各负责什么

删除挂点对应的拉普拉斯矩阵行、列后，原图与叶子变成两个独立矩阵块。原图对加边效果的修正是一个非负数，恰在它是以挂点为中心的星形时为零。剩下的困难是比较不同的叶子连法：差值里有一项带负号，不能把逆矩阵的上下界分别代进去。论文第 3 节把两项并成一个半正定矩阵的迹，得到保留叶子度数信息的下界，并刻画了何时取等。第 4 节再从这个下界推出两条门槛。

脚本走另一条路：构造整张图的转移矩阵，直接用整数特征多项式算 Kemeny 常数。它检查了 2 至 7 个顶点上全部 **1,245 种非空、互不同构的加边图**，包括不连通图和有孤立点的图。四种新边权下共检查 21,044 组星形原图参数，以及 752 组其他有根原图测试（含非均匀边权和非中心挂点），另有三个普通无权星的手算对照。大部分星形测试用一条具有指定电导的原图边，以便恰好落在临界点。**没有穷举所有原图；任意规模的结论来自证明。**

**机器证明（Lean 4）：** `lean/` 目录用 Lean 4（`v4.36.0` + Mathlib `v4.36.0`）对正文主要定理做了完整形式化验证——包含 Kemeny 常数与起点无关性、接地拉普拉斯恒等式、宿主惩罚分离、Proposition 3 及其完全多部图取等刻画、Theorem 1 与 Theorem 2（含临界等号构型与阈值下反例）以及第 5 节数值推论——全程零 `sorry`，且 `#print axioms` 审查仅依赖 Lean 标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

## 复现

在本目录运行。核验只依赖 Python、NetworkX、SymPy，不需要网络数据、随机种子或 PDF 工具。记录使用 Python 3.11.5、NetworkX 3.2.1、SymPy 1.13.1。

```sh
uv run --no-project --with networkx==3.2.1 --with sympy==1.13.1 python verify.py
uv run --no-project --with typst==0.14.7 python build.py
```

若依赖已安装，可直接运行 `python verify.py`。`--max-k 4` 可做快速复核。构建 PDF 使用 Typst 内置字体，不依赖系统安装 TeX。

复现 Lean 4 形式化证明（需已安装 `elan` / `lake`）：

```sh
cd lean
lake exe cache get
lake build
```

GitHub Actions 同时运行精确 Python 校验/PDF 构建（[`.github/workflows/verify.yml`](.github/workflows/verify.yml)）与 Lean 4 完整构建及 `#print axioms` 公理审计（[`.github/workflows/lean.yml`](.github/workflows/lean.yml)）。

## 发布与许可说明

**状态：研究草稿，未投稿。** 已有论文给出了任意加边的充分条件，也已经出现了完全图特例中的 $(k+1)/4$。本稿要主张的是把后者证明为**任意非空加边的最优统一门槛**，以及精确的稀疏预算结果，而不是首次发现这个数。当前版本由 **Luke6B** 在 AI 辅助下完成，尚无独立人类审稿，不主张全球优先权、机构背书或正式发表。跨版本总 DOI：[10.5281/zenodo.24625827](https://doi.org/10.5281/zenodo.24625827)（v0.1.0 归档：[10.5281/zenodo.24625828](https://doi.org/10.5281/zenodo.24625828)）。

本仓库采用双许可协议：
- **代码、Lean 形式化证明与自动化脚本**（`verify.py`、`build.py`、`lean/`、`.github/`）：基于 [MIT License](LICENSE) 开源；
- **论文文稿、中文研究记录与核验输出**（`paper.typ`、`paper.pdf`、`README.md`、`DEEP_RESEARCH_prior-art.md`、`verification.json`）：基于 [CC BY 4.0](LICENSE-CONTENT) 授权。
