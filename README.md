# 一般 Skolem 判定、固定阶确定性多项式时间算法与主单根正性判定 / General Skolem Decidability, Fixed-Order Deterministic Polynomial Time, and Dominant-Simple Positivity

**数学影响力自评 · 菲尔兹奖级影响潜力（一般 Skolem 问题）**　任意阶零点判定把零集结构定理推进到有效计算。评级针对问题本身，已有更早公开的整数版证明。本文手稿另给出固定阶多项式时间论证，该复杂度结论未纳入 Lean 验证。 此分档仅供选题参考，不代表获奖、录用或同行评议结论。

**2026 年 12 月 14 日，Goldbach 项目用 Lean 形式化证明了任意正阶整数线性递推的 Skolem 问题可判定**，即判定序列是否出现零项。项目还形式化证明了**有效 Skolem–Mahler–Lech 定理的整数版**，可计算所有零项的位置，并将它们表示为有限集与有限多个等差数列的并。

[上游主仓](https://github.com/CGandGameEngineLearner/goldbach-proofs)首次合入时间（北京时间）为[完整零集 11:31:35](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10929)、[零点判定 11:34:34](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10930)。[两项整数版主定理均已通过编译和公理检查](https://github.com/OurGoldbachProofs/integer-skolem-lean/actions/runs/49236277772)。更早的 [Baccetti v1.0.0](https://github.com/fcescob/skolem/releases/tag/v1.0.0) 已于北京时间 2026 年 12 月 13 日 09:31:15 公开[同范围的 Lean 判定与零集证明](https://github.com/fcescob/skolem/blob/31fa2fa0a4895f0bd7d2bbe0518a1d750a43c5fb/Audit.lean#L9-L20)。本项目不主张全球首证。

## 与 Baccetti 首版证明的区别

双方都处理任意正阶整数递推，允许重根，并给出完整零集的有限描述。**最值得区分的是固定阶时的计算成本，以及正性判定允许哪些重根。** 以下比较[我们的手稿（定理 1–3）](https://github.com/OurGoldbachProofs/anon-manuscript/blob/74aa54e057/13-general-skolem-decidability-and-positivity/paper/main.tex)与 [Baccetti 首版论文](https://github.com/fcescob/skolem/blob/31fa2fa0a4895f0bd7d2bbe0518a1d750a43c5fb/paper/skolem.tex)，仅列两篇论文直接陈述的结果。

| 问题 | 我们的手稿 | Baccetti 首版 |
|---|---|---|
| 零点判定与完整零集 | 直接接受精确给出的代数数系数和初值 | 主定理以整数系数和整数初值表述 |
| 算法需要多长时间 | 对每个固定阶，整数输入的判定和完整零集输出都可在输入二进制长度的确定性多项式时间内完成。阶数可变时不作此承诺 | 给出随阶数与输入数值上界变化的可计算停止界，未在首版中给出相同的多项式时间保证 |
| 处处非负与最终非负 | 对实值代数递推，按周期拆分并合并同类项后，每个非零尾部子序列中，模最大的根所乘的多项式都须为常数 | 要求特征根全部互异且非零，给出仅依赖阶数与输入数值上界的统一检查截止点 |

例如，$u_n=3^n+n2^n$ 的最小特征多项式为 $(x-3)(x-2)^2$。重根 2 只产生增长较慢的项，主根 3 的系数恒为 1。因此它满足我们手稿的正性条件，却不满足对方正性定理的单根条件。这个例子只说明假设的差别，双方的零点判定都允许重根。

**证明路线也有区别。** 我们从 OpenAI 的有效截断 Vojta 不等式出发，逐处控制接触项，构造无加法误差的高度比较，再沿例外子簇降维。固定阶分析还要单独处理远处的多项式公共根，避免直接计算巨大幂。Baccetti 从同一工作的算术 Jacobian 估计出发，用两组对数微分和刚性引理控制抵消，再按求和项数下降，导出停止界。

**验证范围**　[配套 Lean 仓库](https://github.com/OurGoldbachProofs/integer-skolem-lean)列出逐项定理与构建记录。固定阶多项式时间界属于论文论证，不能从 Lean 的可计算性定理推出。以上差异也不足以确定全球优先权。

## 手稿与验证范围

**[Lean 复现与逐题清单](https://github.com/OurGoldbachProofs/integer-skolem-lean)**　配套仓库主分支现含整数与共同本原元编码的代数数递推判定和零集分解，以及受限正性定理。固定阶多项式时间结论仍按本文手稿评价。

The [Lean audit](https://github.com/OurGoldbachProofs/integer-skolem-lean/blob/main/Audit.lean) includes algebraic zero sets and restricted positivity. The fixed-order complexity argument is outside its scope.

对任意有限阶 $`k \ge 1`$、任意精确给出的代数系数 $`c_0, \ldots, c_{k-1} \in \overline{\mathbb{Q}}`$ 与初值 $`u_0, \ldots, u_{k-1} \in \overline{\mathbb{Q}}`$（允许任意重根与零特征根），我们直接从已证的有效截断 Vojta 定理（OpenAI, Dec 2026, `383 Theorem A`）出发，给出**一般 Skolem 问题与有效 Skolem–Mahler–Lech 定理**的完整自包含证明：存在统一停机算法，输出有限点集 $`E \subset \mathbb{N}_0`$ 与有限条等差数列 $`(b_\nu, L_\nu)`$ 使得 $`\{j \ge 0 : u_j = 0\} = E \cup \bigcup_\nu (b_\nu + L_\nu \mathbb{N}_0)`$。证明不需要指数局部整体原理、任何版本的 $`p`$-进 Schanuel 假设、加强的 Cramér 假设或 2026 年 12 月 7 日的任何未证声明。关键技术由四项自包含构造闭合：（1）直接借助对数 Gauss 映射 $`\gamma : V \dashrightarrow \operatorname{Gr}(d, m-1)`$ 与泛纤维曲线留数，证明**剔除环面内部吹起例外因子 $`E_{\mathrm{int}}`$** 后的对数典范丛 $`B = K_X + D`$ 仍为大线丛；（2）通过图 Segre 嵌入方程 $`\prod_{i=1}^m Z_{ri} = 0`$ 实现每个非排除有限位上的**逐位精确接触等式** $`N_{S_1}^{(1)}(D, \tilde{x}_n) = R_{K', S_1}(y)`$；（3）以适配截面 $`s \in H^0(X, aB - H)`$ 的生成列恒等式 $`v_0 \cdots v_{a-2} v_{a-1, j} = u^a s Y_j`$ 彻底消去高度比较误差（$`M_{\mathrm{comp}} = 0`$）；（4）结合单位根阶界 $`q \le 2 D_K^2`$、严格降维、Kronecker 定理（覆盖单位圆上的 Salem 代数单位）与闭式有理停止界 $`N_{\mathrm{node}}`$。进一步地，在 $`\mathbb{Q}`$ 上执行带次数界 $`r = b`$ 的单次几何递归得到与递推无关的统一高度界 $`h(y) \le A_{m, b}(d(F) + R_F(y)) + B_{m, b}`$；配以 $`\mathbb{Q}`$ 上的 Newton–Hensel Jordan–Chevalley 分裂 $`T = S(I + N)`$ 与 Sturm 实根隔离，证明对**每个固定阶 $`k`$**，整数线性递推的一般 Skolem 问题与完整零集输出均属于**确定性多项式时间 $`\mathsf{P}`$**。最后，通过在 $`(\mathbb{P}^1)^s`$ 的对数消解上主动标记主和零集 $`D = D_0 + E`$ 并再次调用 `383 Theorem A`，在不依赖 Baker 或 Schanuel 的前提下导出有效指数下界 $`\lvert F(\xi^n) \rvert \ge c \exp(-\eta n)`$，从而完全决定主根均为常系数（含全部单根）的实值代数递推之 **Positivity 与 Ultimate Positivity**，并明确隔离一般重根正性壁垒 $`n(1 - \cos n\theta) + c \sin n\theta`$。**证据为纸面证明稿与纯标准库确定性有限核验，未经独立同行评议，全文尚未全部形式化，已形式化部分见配套仓库。**

For any finite order $`k \ge 1`$ and effectively given algebraic coefficients $`c_0, \ldots, c_{k-1} \in \overline{\mathbb{Q}}`$ and initial values $`u_0, \ldots, u_{k-1} \in \overline{\mathbb{Q}}`$ (allowing arbitrary repeated roots and zero characteristic roots), we give a self-contained proof of **General Skolem Decidability and Effective Skolem–Mahler–Lech** directly from the established Effective Truncated Vojta Theorem (OpenAI, Dec 2026, `383 Theorem A`) alone—without exponential local-global hypotheses, $`p`$-adic Schanuel, strengthened Cramér conjectures, or any unproved Dec 7 announcement. A uniform halting algorithm computes a finite set $`E \subset \mathbb{N}_0`$ and finitely many arithmetic progressions $`(b_\nu, L_\nu)`$ with $`\{j \ge 0 : u_j = 0\} = E \cup \bigcup_\nu (b_\nu + L_\nu \mathbb{N}_0)`$. Four self-contained mechanisms close the descent: (1) a first-principles proof that $`B = K_X + D`$ is big when $`D = (\pi^{-1}(\overline{V} \setminus T_m))_{\mathrm{red}}`$ **omits all interior blowup exceptional divisors $`E_{\mathrm{int}}`$**, via the logarithmic Gauss map $`\gamma : V \dashrightarrow \operatorname{Gr}(d, m-1)`$ and generic-fiber curve residues; (2) exact place-by-place boundary contact equality $`N_{S_1}^{(1)}(D, \tilde{x}_n) = R_{K', S_1}(y)`$ at every finite place outside $`S_1`$ via Segre graph equations $`\prod_{i=1}^m Z_{ri} = 0`$; (3) adapted generating lists satisfying $`v_0 \cdots v_{a-2} v_{a-1, j} = u^a s Y_j`$ eliminating the height comparison constant completely ($`M_{\mathrm{comp}} = 0`$); and (4) strict dimension descent with torsion bound $`q \le 2 D_K^2`$, Kronecker's theorem (including Salem unit-circle units), and a closed-form rational stopping bound $`N_{\mathrm{node}}`$. Running the recursion once over $`\mathbb{Q}`$ with degree bound $`r = b`$ yields a recurrence-independent uniform height bound $`h(y) \le A_{m, b}(d(F) + R_F(y)) + B_{m, b}`$; combined with rational Newton–Hensel Jordan–Chevalley splitting $`T = S(I + N)`$ over $`\mathbb{Q}`$ and Sturm root isolation, this decides General Skolem and computes the full zero set for integer recurrences in **deterministic polynomial time ($`\mathsf{P}`$) for every fixed order $`k`$**. Finally, marking the dominant-sum zero locus $`D = D_0 + E`$ on a log-resolution of $`(\mathbb{P}^1)^s`$ yields an effective exponential lower bound $`\lvert F(\xi^n) \rvert \ge c \exp(-\eta n)`$ directly from `383 Theorem A`, deciding **Positivity and Ultimate Positivity** for all dominant-simple real algebraic LRS while explicitly isolating the repeated-dominant-root wall $`n(1 - \cos n\theta) + c \sin n\theta`$. **The evidence consists of a paper proof manuscript and deterministic finite checks in pure Python stdlib. Independent peer review is pending. The companion Lean repository covers selected results.**

[英文论文 / PDF (13 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

给定 $`k \ge 1`$ 与 $`u_0, \ldots, u_{k-1}, c_0, \ldots, c_{k-1} \in \overline{\mathbb{Q}}`$，定义线性递推数列 $`u_{j+k} = \sum_{i=0}^{k-1} c_i u_{j+i}`$（$`j \ge 0`$）。对 $`m \ge 2`$，令 $`T_m = \{[y_1 : \cdots : y_m] \in \mathbb{P}^{m-1} : \prod_i y_i \neq 0\} \simeq \mathbb{G}_m^{m-1}`$，$`H_m = \{\sum_i y_i = 0\}`$，并令 $`U_m \subset H_m \cap T_m`$ 为删去全部非空真子和超平面 $`\sum_{i \in I} y_i = 0`$ 后的非退化开集。 / Given $`k \ge 1`$ and algebraic data $`u_0, \ldots, u_{k-1}, c_0, \ldots, c_{k-1} \in \overline{\mathbb{Q}}`$, define $`u_{j+k} = \sum_{i=0}^{k-1} c_i u_{j+i}`$ ($`j \ge 0`$), and let $`U_m \subset H_m \cap T_m`$ denote the non-degenerate open subset where no proper nonempty subsum vanishes.

```math
\{j \ge 0 : u_j = 0\} = E \cup \bigcup_{\nu} (b_\nu + L_\nu \mathbb{N}_0),
\qquad
N_{S_1}^{(1)}(D, \tilde{x}_n) = R_{K', S_1}(y) := \frac{1}{[K':\mathbb{Q}]} \sum_{\substack{w \notin S_1 \\ \exists i, j : v_w(y_i) \neq v_w(y_j)}} \log \mathrm{N}w,
```

```math
h(\pi x) \le a\,h_{B, \mathrm{pres}}(x) \quad (M_{\mathrm{comp}} = 0),
\qquad
h([y]) \le 2a\bigl(d(K') + R_{K', S_1}(y) + C\bigr),
\qquad
N_{\mathrm{node}} = \left\lceil \left(1 + \frac{L_1 + L_0 + 2\delta}{\delta}\right)^2 \right\rceil.
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem 1** · 一般 Skolem 与有效 SML | 任意有限阶、任意代数系数与初值（允许重根与零根），直接由 `383 Theorem A` 给出停机算法输出完整零集 $`E \cup \bigcup_\nu (b_\nu + L_\nu \mathbb{N}_0)`$；含对数 Gauss 映射大性、$`M_{\mathrm{comp}} = 0`$、Segre 接触 `(3)` 与闭式停止界 `(14)` / General Skolem decidability and effective Skolem–Mahler–Lech over $`\overline{\mathbb{Q}}`$ directly from `383 Theorem A` alone | [PDF §§2–5](paper/main.pdf) · [手稿 / Notebook §§1–5](MANUSCRIPT.md) |
| **Theorem 2** · 统一非退化界与固定阶 $`\mathsf{P}`$ | 对每个 $`m \ge 2, b \ge 1`$ 存在可算常数使 $`h(y) \le A_{m, b}(d(F) + R_F(y)) + B_{m, b}`$（$`[F:\mathbb{Q}] \le b, y \in U_m(F)`$），含有效 $`S`$-单位方程求解；对**每个固定阶 $`k`$** 与整系数界 $`M \ge 2`$，除共同多项式根外零指标 $`\le C_k(1 + \log M)`$，经 $`\mathbb{Q}`$ 上 Newton–Hensel 分裂 $`T = S(I+N)`$ 与 Sturm 隔离在**确定性多项式时间 $`\mathsf{P}`$** 内输出完整零集 / Uniform bounded-degree height bound, effective $`S`$-unit equations, and deterministic polynomial time ($`\mathsf{P}`$) for integer LRS of every fixed order $`k`$ | [PDF §§6–7](paper/main.pdf) · [手稿 / Notebook §5.4](MANUSCRIPT.md) |
| **Theorem 3** · 多项式指数方程与主单根正性 | 推广至双向递推、非互素同时 Skolem 与单变量多项式指数方程 $`\sum_i P_i(n) \prod_\ell b_{i\ell}^{n^\ell} = 0`$；对任意主根为常系数的实值代数 LRS（含全部单根递推），通过标记零集 $`D = D_0 + E`$ 在 `383 Theorem A` 下导出 $`\lvert F(\xi^n) \rvert \ge c \exp(-\eta n)`$，完全决定 Positivity 与 Ultimate Positivity / Extensions to bidirectional, simultaneous, and higher-exponent sums; decidability of Positivity and Ultimate Positivity for dominant-simple real algebraic LRS | [PDF §8](paper/main.pdf) · [手稿 / Notebook §6](MANUSCRIPT.md) |
| **结构壁垒与反例 / Obstructions** | $`H_4`$ 圆锥曲线 $`y(2^j) = [4^j : -(1-2^j)^2 : -2^{j+1} : 1]`$（$`\max R_{\mathbb{Q}}/h = 0.646241 \le 0.75`$）与样本 E 内部尖点 $`W(t)`$ 分别揭示单层例外与内部吹起边界；Bacik 反例 $`v_n = (1+2^n)(1+(-4)^n)`$ 击穿逐素幂局部整体；一般重根正性壁垒 $`n(1 - \cos n\theta) + c \sin n\theta`$（$`\lambda = (3+4i)/5`$） / Smooth $`H_4`$ conic obstruction, interior cusp $`W(t)`$, Bacik prime-power counterexample, and repeated-dominant-root positivity wall | [PDF §9](paper/main.pdf) · [手稿 / Notebook §§0.2, 6.2, 7](MANUSCRIPT.md) |
| **确定性有限核验 / Finite checks** | 5 模块纯标准库脚本：5 组 5–8 阶对抗递推（$`0 \le n \le 10^4`$）、$`H_4`$ 曲线（$`j = 2..60`$）、$`M_{\mathrm{comp}} = 0`$ 与停止界、$`7 \times 7`$ 有理 Newton–Hensel 还原 `X - 7`、Bacik 反例与重根正性壁垒 | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**诚实边界与优先权界定 / Honest boundaries & priority scope**　本文不宣称给出随阶数 $`k`$ 可变的多项式时间算法或可实用实施的常数；一般重根（存在非常数主多项式系数）的 Positivity / Ultimate Positivity 仍属开放问题；本文也不推出指数局部整体原理。关于历史与同期工作（检索截止 **2026-12-13**）：**我们不宣称首度提出 Skolem 判定结论，亦不宣称全球首证**——Alpöge 与合作者于 2026 年 12 月 7 日公开的仅含声明档案（`alpo.ge/statements_only.tar.gz`，SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`，共 41 份以 `:= sorry` 结尾的声明文件）已公告整数 Skolem 判定与完整零集（但无可读证明），Goel（`Hexagon 2612.01119v1`）在该未证有效子空间声明下给出多项式指数和零点界。本文严格隔离所有 12 月 7 日未证声明，将贡献准确界定为：**完全从已证 `383 Theorem A` 出发的独立、自包含证明、精确零误差有效化，以及固定阶 $`\mathsf{P}`$ 复杂度与主单根正性推论**。 / Variable-order polynomial time, practical constants, repeated-dominant-root positivity, and the exponential local-global principle remain open. We make **zero claim of being the first announcement**: Alpöge's Dec 7, 2026 statement-only archive (`alpo.ge/statements_only.tar.gz`, SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, 41 `sorry` files, no readable proofs) announced integer Skolem decidability and Goel (`Hexagon 2612.01119v1`) deduced polynomial-exponential bounds assuming that unproved statement. We strictly isolate all Dec 7 statement-only files and scope our contribution to an independent, self-contained proof directly from proved `383 Theorem A`, together with the fixed-order $`\mathsf{P}`$ and dominant-simple positivity theorems.

## 研究背景与证明方法 / Context and proof method

- **文献对比与一手核对 / Literature context (cutoff 2026-12-13)**：Skolem（1934 斯德哥尔摩报告 / 1935 会议录）奠定零点结构基础；[Lipton–Luca–Nieuwveld–Ouaknine–Purser–Worrell (LICS 2022)](https://people.mpi-sws.org/~joel/publications/skolem_five22.pdf) 解决可逆 $`\le 7`$ 阶及局部整体下的 5 阶；[Bilu 等 (MFCS 2022)](https://arxiv.org/pdf/2204.13417) 在弱 $`p`$-进 Schanuel 与指数局部整体下处理单根；[Bacik–Ouaknine–Purser–Worrell (STACS 2026, `2504.14413v4`)](https://arxiv.org/abs/2504.14413v4) 处理互素同时 Skolem；[Piotr Bacik (`2609.16392`)](https://arxiv.org/pdf/2609.16392) 给出 $`(1+2^n)(1+(-4)^n)`$ 逐素幂反例；[Luca–Ouaknine–Worrell (`2607.15510`)](https://arxiv.org/abs/2607.15510) 在加强 Cramér–Granville 下给出大高度界；[Ouaknine–Worrell (`1309.1914`, `1307.2779`)](https://arxiv.org/pdf/1309.1914) 刻画单根最终非负性与重根正性困难。逐行核对 OpenAI Dec 12, 2026 发布源码（`CONTENTS.md`, `382`–`384`, `Vojta/main.tex`）确认其并未陈述或证明一般 Skolem 判定（其 §15 的几何下降留待本文完成分支大性、精确接触与无误差高度呈示）。 / Prior decidability results required low order, reversibility, simplicity, local-global hypotheses, or strengthened Cramér bounds. Direct inspection of OpenAI's Dec 12, 2026 release (`382`–`384`) confirms it neither states nor proves General Skolem Decidability.
- **核心机制 1：剔除内部例外因子 $`E_{\mathrm{int}}`$ 的直接大性证明**：Kawamata（1981 *Compositio* Thms 13, 27）要求正规簇与有限态射，不能直接套用非有限吹起消解 $`\pi : X \to \overline{V}`$，亦不能由 $`K_X + D + E_{\mathrm{int}}`$ 的大性倒推 $`K_X + D`$ 的大性。我们证明对数形式 $`\omega_i = d\log(\pi^* t_i) \in H^0(X, \Omega^1_X(\log D))`$ 在 $`E_{\mathrm{int}}`$ 上无极点，其 $`d`$ 重外积实现 $`K_X + D`$ 截面给出的对数 Gauss 映射 $`\gamma : V \dashrightarrow \operatorname{Gr}(d, m-1)`$；若像维数 $`< d`$，在几何泛纤维取光滑射影曲线 $`C/\bar{L}`$ 并对非常数坐标取留数，直接在**泛点**得到固定非零整余角色 $`a \in W \cap \mathbb{Z}^{m-1}`$，经对数向量场 $`\delta = \sum a_i t_i \partial_{t_i}`$ 与 Vandermonde 系统迫使某个真子和恒零，矛盾，故 $`B = K_X + D`$ 必大。配合绝对素分解与 Bravo–Encinas–Villamayor 概形交 SNC 证书，全程在调用 `383 Theorem A` 前完成几何验证。
- **核心机制 2：Segre 图接触 `(3)` 与零误差高度呈示 `(8)`**：在 $`(j, \pi) : X \hookrightarrow \mathbb{P}^N \times \mathbb{P}^{m-1}`$ 的 Segre 坐标 $`Z_{ri} = z_r y_i`$ 上提交接触方程 $`\prod_{i=1}^m Z_{ri} = 0`$，使得约化即使落入 $`V`$ 的内部奇点也不产生伪接触，在每个 $`w \notin S_1`$ 严格满足 $`N_{S_1}^{(1)}(D, \tilde{x}_n) = R_{K', S_1}(y) \le C_1 \log(n+2) + C_2`$。随后交错搜索非零截面 $`s \in H^0(X, aB - H)`$ 并构造生成列 $`\mathcal{U}, \mathcal{V}`$ 满足 $`v_0 \cdots v_{a-2} v_{a-1, j} = u^a s Y_j`$，将相同呈示 $`h_{B, \mathrm{pres}} = h(\mathcal{V}) - h(\mathcal{U})`$ 同时提交给 `383 Theorem A` 中的 $`K_X + D`$ 与 $`A = B`$，精确给出 $`M_{\mathrm{comp}} = 0`$ 与式 `(10)`。
- **核心机制 3：统一有界次数高度界与固定阶 $`\mathsf{P}`$ 分裂**：在 $`\mathbb{Q}`$ 上以 $`r = b`$ 运行单次无排除位几何递归（借 `383 Theorem A` 容许非几何整输入与判别式传递 $`R_{F_0} - R_F \le d(F) - d(F_0)`$），得到仅依赖 $`(m, b)`$ 的统一常数；对固定阶 $`k`$ 整系数递推，结合 Cramer 系数界、有界次非扭统一正下界 $`\delta_D`$ 与 $`\mathbb{Q}`$ 上迭代 $`S_{j+1} = S_j - f(S_j)f'(S_j)^{-1}`$ 的 Jordan–Chevalley 分裂及 Sturm 实根隔离，将全部共同多项式根与孤立相消零点一并在确定性多项式时间内算尽。
- **核心机制 4：标记主和零集的正性下界**：对主单根实递推，在 $`(\mathbb{P}^1)^s`$ 消解上主动把 $`E = \overline{\{F \circ \pi = 0\}}`$ 纳入边界 $`D = D_0 + E`$（无需 $`K_X + D`$ 大），利用紧集 $`\pi^{-1}((S^1)^s)`$ 上的局部标架比较与实闭域量词消去，直接从 `383 Theorem A` 导出有效指数下界 $`\lvert F(\xi^n) \rvert \ge c \exp(-\eta n)`$，彻底闭合 Positivity 与 Ultimate Positivity。

## 构建与核验 / Build and verification

本目录 `scripts/verify.py` 仅使用 Python 标准库（零第三方依赖，无随机源、主机名与时间戳），已完成独立双回放 `cmp` 逐字节一致校验。LaTeX 预印本经 `latexmk` / `pdflatex` 零报错、零溢出框编译为 13 页 PDF。 / `scripts/verify.py` uses only the Python standard library with zero third-party dependencies and passed independent double-replay `cmp` verification . The LaTeX preprint compiled cleanly to 13 pages with zero errors or overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`3ba94c9d925d03f5f73428b83faa84ef32788ab448a5fd5fff65394c46691eb7`

- **核验范围 / Verification scope**：
  - **Module 1**：5 组 5–8 阶对抗递推（`A` 等模四复主根 $`\lvert a \rvert = \lvert b \rvert = 65`$；`B` $`\mathbb{Q}(\sqrt{13})`$ 上 Salem 单位圆代数单位加三次前因子 $`n^3-2`$；`C` 7 阶分母与公因子 $`(n-7)/6`$ 含 $`n=10,20`$ 约分校验；`D` 8 阶单位根合并、全偶 AP 与 $`n=3`$ 非极小分裂零点；`E` 8 阶零根瞬态与 $`\mathbb{G}_m^3`$ 内部尖点 $`W(t)`$ 在 $`p=5`$ 无伪接触）在 $`0 \le n \le 10^4`$ 逐窗通过递推残差与精确零集检验。
  - **Module 2**：$`H_4`$ 光滑圆锥曲线 $`y(2^j) = [4^j : -(1-2^j)^2 : -2^{j+1} : 1]`$（$`j = 2 \dots 60`$）全部 14 个非空真子和非零且 $`\max R_{\mathbb{Q}}/h = 0.646241 \le 0.75`$。
  - **Module 3**：240 组精确有理验证 $`M_{\mathrm{comp}} = 0`$ 恒等式 `(8)`（$`a = 1 \dots 5`$）、精确验证 $`\varphi(q)^2 \ge q/2`$（$`1 \le q \le 2000`$，最小比 $`1/2`$）及闭式停止界 `(14)`。
  - **Module 4**：在 Case C 的 $`7 \times 7`$ 伴随矩阵上精确有理执行 4 步 Newton–Hensel 分裂 $`T = S(I+N)`$，验证 $`f(S) = 0, SN = NS, N^4 = 0 \neq N^3`$，首一 $`\gcd_j F_j(X) = X - 7`$。
  - **Module 5**：验证 Bacik 反例 $`v_n = (1+2^n)(1+(-4)^n)`$ 在 $`n \le 500`$ 非零、模全部 24 个奇素数幂 $`p^a`$（$`p \le 97, a = 1, 2`$）有解但模 15 无解；验证 6 阶重主根正性壁垒（$`\lambda = (3+4i)/5, c = 2`$）在 $`n \le 1000`$ 精确命中负项（$`n = 27`$）。
- **证明与形式化边界 / Proof & formalization status**：有限确定性核验检验样本递推、接触等式、高度呈示恒等式与有理分裂算法，不替代一般情况的理论证明或独立同行评议。本目录未做 Lean 4 形式化编译或公理审计。 / Finite checks verify concrete recurrences, contact formulas, presentation identities, and rational splitting; they do not replace the general proof or independent peer review. No Lean 4 build or axiom audit has been performed for this folder.

## Lean 4.36.0 社区形式化任务 / Lean 4.36.0 community formalization tasks

原六项均已获上游验收。[扩展后的任务记录及源码对应关系](https://github.com/OurGoldbachProofs/integer-skolem-lean/blob/main/TASKS.md)。

| 任务编号 / Task ID | 积分 / Points | 核心目标 / Core Lean 4 target |
| --- | --- | --- |
| [`L-erdos-skolem-vandermonde-cocharacter-nondegeneracy`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-skolem-vandermonde-cocharacter-nondegeneracy) | 480 | 非退化零和的 Vandermonde 余角色常数性与单项式维数计数 / Vandermonde cocharacter constancy & monomial dimension count |
| [`L-erdos-skolem-segre-contact-valuation-algebra`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-skolem-segre-contact-valuation-algebra) | 480 | Segre 坐标本原性与逐位精确接触赋值代数刻画 / Segre primitivity & exact place-by-place contact valuation algebra |
| [`L-erdos-skolem-adapted-presentation-zero-comparison`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-skolem-adapted-presentation-zero-comparison) | 480 | 适配生成列恒等式与零比较误差 $`M_{\mathrm{comp}} = 0`$ / Adapted generating-list identity & zero comparison constant $`M_{\mathrm{comp}} = 0`$ |
| [`L-erdos-skolem-kronecker-height-stopping-threshold`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-skolem-kronecker-height-stopping-threshold) | 480 | 单位根阶界 $`q \le 2\varphi(q)^2`$、Kronecker 高度下界与闭式停止界 $`N_{\mathrm{node}}`$ / Torsion bound $`q \le 2\varphi(q)^2`$, height comparison & stopping bound $`N_{\mathrm{node}}`$ |
| [`L-erdos-skolem-jordan-chevalley-newton-hensel-splitting`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-skolem-jordan-chevalley-newton-hensel-splitting) | 480 | $`\mathbb{Q}[T]`$ 上 Newton–Hensel Jordan–Chevalley 分裂与共同根保持 / Rational Newton–Hensel Jordan–Chevalley splitting & common-root invariance |
| [`L-erdos-skolem-dominant-simple-positivity-threshold`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-skolem-dominant-simple-positivity-threshold) | 480 | 有效指数下界、主单根正性有限前缀归约与稠密轨道负值判据 / Exponential lower bound, finite-prefix positivity reduction & dense-orbit negativity |

## 提交与贡献 / Contributions and milestones

以下记录为本稿件审稿修复、确定性核验与成稿时间。 / The table below records the hostile-referee repair, deterministic verification, and compilation milestones of this manuscript.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 敌对审稿修复与 5 模块纯标准库双回放 / Hostile-referee repair & deterministic replay | Anon. · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 UTC+8 / 2026-12-13 UTC · 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与零警告编译 / Preprint drafting & clean compilation | Anon. · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 UTC+8 · 13 页，0 错误 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | Anon. · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **Anon.** · [论文 / Paper (13 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](LICENSE)

AI 辅助起草、敌对审稿核对及编写确定性核验脚本。引用下列手稿版本时请保留未同行评议状态、所引用的已证 `383 Theorem A` 输入说明及对同期未证公告的界定。 / AI assisted with drafting, hostile-referee auditing, and verification coding. Please retain the unreviewed manuscript status, the stated `383 Theorem A` input, and the priority scope when citing this version.

```bibtex
@unpublished{Anon2026GeneralSkolemDecidability,
  author = {Anon.},
  title  = {General Skolem Decidability, Fixed-Order Deterministic Polynomial
            Time, and Dominant-Simple Positivity from Effective Truncated Vojta},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, https://github.com/OurGoldbachProofs/general-skolem-decidability}
}
```
