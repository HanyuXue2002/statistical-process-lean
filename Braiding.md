# Generalized Braiding 的 Lean 证明

[总入口](Braiding.lean) · [公理检查](verification.txt)

下表按论文中的命题编号列出结果，TeX 标签便于对应不同版本。所有商群均在 Lean 内构造。5.5 的一般好覆盖证明和 5.6 的棱柱同构、自然性与几何输入见下文。本文档不对 FDQC 深度或 sFDQC 的传递性作假设。

| 论文 | 可检查的主声明 | 覆盖范围 |
| --- | --- | --- |
| 2.1 `thm:elementary-hopping-algebra` | [Regular.Cocycle.elementary_hopping_algebra](Braiding/Regular.lean) | 有限矩阵模型中的唯一展开和反向交换子 |
| 2.7 `thm:process-initial-state` | [Vacuum.scalar](Braiding/Vacuum.lean) | 不加 ZZ，含逆步的统计词在真空轨道给出同一相位 |
| 2.8 `thm:hopping-statistics` | [Vacuum.label、strict_iff、finite_detection](Braiding/Vacuum.lean) | 复用原库的有向球面三角棱柱同构，将零类和有限探测直接表述在该上同调上 |
| 3.1 `thm:dual-operator-algebras` | [Regular.Cocycle.dual_operator_algebras](Braiding/Regular.lean) | 全背景直和中的相互交换子、唯一保序反线性星同构 |
| 4.1 `thm:cp-flow` | [PolyFlow.rationalClassification](Braiding/PolyFlow.lean) | 多边形顶点方程，逐面装饰商，标准解、读出与单边探测 |
| 5.5 `thm:weak-transport-statistics` | [Cover.goodClassification、goodClassification_mk、good_unique_standard](Braiding/GoodCover.lean) | 一般有限好覆盖上的分类、指定三角棱柱代表和唯一的上同调类，允许非诱导子复形 |
| 5.6 `thm:cp-general-flow` | [棱柱同构](Braiding/PrismIdentification.lean)、[群与系数的自然性](Braiding/PrismNatural.lean)、[空间拉回](Braiding/PrismSpatial.lean)、[局部探测](Braiding/LadderDetection.lean) | 附录的两个棱柱积分之差给出自然同构，单形探测和球上相对消去成立 |

除 `PolyFlow` 和旧库的声明外，上表省略了命名空间 `Braiding`。

## 2.1 与 3.1 的输入

[Duality.lean](Braiding/Duality.lean) 直接使用有限复矩阵。一般形式以对易方形及两个三角形的相位关系为输入。[Regular.lean](Braiding/Regular.lean) 从一个归一化、满足结合律的幺模乘子推出这些关系。令 $d:S\to A$，态以 $(\phi,A)$ 标记。标准基下 $U(s)$ 的权为 $c(s,\phi;A)$，$T(-s)$ 的权为 $\overline{c(\phi-s,s;A)}$，且允许任意共同的基矢选相。在零背景切片，展开系数的定义域是 $\operatorname{im}d$，对称性由 $\ker d$ 标记。此处没有施加 ZZ。这里证明的是正文的有限维代数结论，未从路径积分重新构造所有背景上的乘子。

## 2.7 与 2.8 的区别

[Source.lean](Braiding/Source.lean) 的 `LocalProduct` 只要求局域表和结合律。统计词的条件是总步长为零，且在每一次同时的局域换基下相位不变。逆步在对应正向边的起点读数。`translated` 显式给出从一个背景平移到另一背景的局域换基，`on_orbit` 甚至只要求在一个初态检验不变性。`run_forgetZZ` 将带 ZZ 情形与旧库同一个词的递推对齐。这里只用乘法律给出的词正规形，不需要假定每个构形扇区一维。

2.8 使用原库 `GeneralSphereT.Transport.Prism.triangulatedSphereTriangleIso` 和其代表公式。原库的球面输入包括几何实现到标准球面的同胚、纯性、有向系数为 $\pm1$ 和基本链边界为零。Lean 中移动量的次数 $n$ 是正文的 $q-1$。同一组有限的词在每个初态都能区分全部上同调类，有限性结论使用 $G$ 有限。

## 4.1 的组合模型

[PolyLocalFlow.lean](Braiding/PolyLocalFlow.lean) 的 `Mesh` 给出两面邻接、顶点周围无重复的面循环、面邻接图连通以及每个面周围的连通性。每个顶点可有任意多个相邻面（至少三个）。代码以这些组合数据为输入，没有从拓扑球面的公理推导它们。`PolyFlow.H2` 是平凡作用的归一化群 2-cocycle 模 coboundary，`IndexGroup` 将正有理数乘法群用加法记号书写，对应 $\ln\mathbb Q_{>0}^{\times}$。

商掉的是单面装饰生成的子群。可用 `classification_symm` 检查标准代表，`single_face_formula` 检查单面改标的读数，`classification_independent` 检查所选面的无关性，`single_edge_detection_global` 检查单边消失推出类为零。

## 5.5 一般好覆盖上的分类

[GoodCover.lean](Braiding/GoodCover.lean) 的 `goodClassification` 给出正文的加法同构，`goodClassification_mk` 给出逐点的三角棱柱公式，`good_unique_standard` 证明任意乘子可用同一次局域换基化为标准乘子，且相应的上同调类唯一。换基函数本身可以有多种选择。

Lean 中 $n=q-1$，$n<d$。输入为有限有序剖分、到标准球面的实现同胚、纯性、闭的定向基本链、有限 Abelian 群 $G$，以及有限子复形覆盖 $\mathcal D$。[GoodFilling.lean](Braiding/GoodFilling.lean) 的 `Cover.Good` 要求对每个非空指标族，若相应的交非空，则这个交在它自己的顶点集上的几何实现可缩。区域可以是非诱导子复形。补全空间的同调、交集中的整数填充和下述整数判据都由这些输入推出。

### 两种补全的作用

一个区域可能同时含有一条边的两个端点，却不含这条边。因此，只用顶点集表示区域会丢失局域读数的信息。证明分四步。

1. **保持基本类。** 记 $Y_V$ 为各区域的顶点集所张成的满单形之并，$Y_F$ 为各区域的非空面集所张成的满单形之并。原复形分别由恒等映射和 $v\mapsto\{v\}$ 嵌入两个补全。[GoodCarrier.lean](Braiding/GoodCarrier.lean) 在每个非空交中给出普通整数链的填充，包含退化单形和零次增广。[CoverComparison.lean](Braiding/CoverComparison.lean) 按维数构造局域链逆和双向链同伦。[CoverCone.lean](Braiding/CoverCone.lean)、[CoverEnlargement.lean](Braiding/CoverEnlargement.lean) 和 [GeneralRegionOrientationCycle.lean](Braiding/GeneralRegionOrientationCycle.lean) 将比较传到相对锥，并证明原基本链在两个补全上补零后仍代表生成元。
2. **单射。** 将区域乘子拉到 $Y_V$。由 [Completion.lean](Braiding/Completion.lean) 的 `compatible`，复合后的映射正是 $Y_V$ 上的棱柱同构，所以不同上同调类在区域局域换基下仍然不同。
3. **保留全部区域读数。** 在 $Y_F$ 上沿面包含的旗标作细分。反向链映射在所有相关区域的交中填充，遇到旗标时可限制在其最大面内。[GeneralRegionCarrier.lean](Braiding/GeneralRegionCarrier.lean) 证明细分后再返回在每条整数链上都等于恒等。[GeneralRegionRead.lean](Braiding/GeneralRegionRead.lean) 因此得到从区域乘子类到 $Y_F$ 上乘子类的分裂单射。
4. **满射。** 从原复形的逐面乘子类经过区域乘子类到 $Y_F$ 的逐面乘子类，复合是单射。两端都与同一个整数过程群的圆值对偶同构。[ReadDual.lean](Braiding/ReadDual.lean) 证明此映射来自整数过程群之间的反向映射。由对偶分离性，反向映射为满射。$G$ 有限保证整数过程群有限生成，故两同构群之间的这个满射是同构。对偶回去，复合为满射。再由第三步的单射，所有区域乘子类都有正文指定的代表。

### 与一般覆盖判据的关系

[Region.lean](Braiding/Region.lean) 允许任意有限子复形覆盖。移动量和背景分别取实际单纯余链和余边界群，分别限制到每个区域中的面。不同读数可归入同一区域。[ReadMap.lean](Braiding/ReadMap.lean) 同时推送乘子和换基，保留逐区域归一化、结合律和 ZZ。[Convention.lean](Braiding/Convention.lean) 将 $A+ds$ 改为 $A-ds$，同时令 $c_T(t,s;A)=-c_U(-t,-s;A)$。原库的 $c_U$ 含一个负号，因此这里得到正文中正号的棱柱积分。

记 $L$ 为顶维单形读数，$M$ 为区域读数。$K_L=\ker(\mathrm{readBoundary}_L)$，$R_L$ 是局域边缘读数为零的关系、结合律关系和 ZZ 关系生成的整数子模。所有子模都在同一个由三角形生成的自由整数模内。[Comparison.lean](Braiding/Comparison.lean) 和 [SphereRegion.lean](Braiding/SphereRegion.lean) 证明，在原定向球面上，正文指定的棱柱映射为双射当且仅当

$$
K_M\cap R_L=R_M,\qquad K_M+R_L=K_L .
$$

这就是 `Cover.Test`，它没有使用乘子分类作为假设。给定这两个等式，`Cover.classification` 给出加法同构，`Cover.classification_mk` 给出逐点公式，`Cover.unique_standard` 给出同时换基和唯一的上同调类。此处不声称换基函数本身唯一。

除一般好覆盖的 `test_of_good` 外，还可在下列几种情形下单独使用该判据。

1. 每个区域包含于某个顶维单形，见 `test_of_inTop`。这时任意读数在另一侧都能局域恢复。
2. 每个区域是诱导子复形，相关交集中的约化整数循环可以填充，且补全后的复形带有下述同调球条件，见 [test_of_completion](Braiding/Completion.lean)。
3. 正文 $q=1$，每个区域内的任意两个顶点可用边路连接，且补全后有相同的同调球条件，见 [test_of_connected](Braiding/Connected.lean)。[顶点读数的比较](Braiding/VertexCover.lean) 本身只需要边路连通。

这里的补全 $Y$ 把每个区域的顶点集张成一个满单形，再取并。要求原基本链在 $Y$ 上按零延拓后仍给出 `IsRelativeHomologySphere`，即该链对应的有向锥相对基本类诱导拟同构。已验证零延拓保留闭性、棱柱公式在限制下相容、补全可以非纯。见 [Naturality.lean](Braiding/Naturality.lean) 与 [AllFaces.lean](Braiding/AllFaces.lean)。[Extension.lean](Braiding/Extension.lean) 与 [Transfer.lean](Braiding/Transfer.lean) 从交集内的整数填充构造链投影及其局域余链截面。

## 5.6 局域输运的分类与探测

令 $n=q-1$，$p=d-m=r+1$，$Q=Q_m$。正文的非平凡范围是 $0\le n\le r$ 且 $p<d$。Lean 的两个次数条件可放宽到 $n<d$ 和 $p<d$。在 $m=0$ 端点，按正文取 $Q_0=0$，由 `zeroClassification` 处理。[LadderDetection.lean](Braiding/LadderDetection.lean) 的 `local_detection` 和 `relative_detection` 统一覆盖上述两种次数情形。系数均取平凡作用的交换群。

### 流商和上同调

[LadderChart.lean](Braiding/LadderChart.lean) 使用实际的 $v\in C^n(X;G)$ 和 $z\in\ker d_X$。`solutions` 把流空间刻画为逐单形局域性、群律和守恒律。`decorations` 把装饰子群刻画为所有 $d_X(\lambda(v)-\lambda(v+z))$，其中 $\lambda$ 只读本面的限制，且 $\lambda(0)=0$。

[LadderClass.lean](Braiding/LadderClass.lean) 的 `sphereClassification` 给出加法同构

$$
H^{p+1}(K(G,q);Q)\simeq\mathcal Z/\mathcal B.
$$

[TimeEM.lean](Braiding/TimeEM.lean) 中的 `EM G q s` 是 $Z^q(\Delta^s;G)$，`EM.Cohomology G Q q p` 取函数余链复形的第 $p+1$ 次上同调。[TimeDK.lean](Braiding/TimeDK.lean) 用标准单形上的取值建立与旧库 Dold–Kan 模型的逐次等价，证明它与每个严格递增的顶点映射相容。[TimeNormalize.lean](Braiding/TimeNormalize.lean) 在任意单纯交换群上逐次消去退化项。[TimeKClass.lean](Braiding/TimeKClass.lean) 的 `normalized_representative` 和 `label_eq_iff` 分别给出归一化代表和余边界判据。

### 几何条件和局部探测

[LinkRealization.lean](Braiding/LinkRealization.lean) 的 `SphereLinks X d` 包含空面的链环，即 $X$ 自身。对预期维数为正的链环，给出几何实现到标准球面的同胚、纯性和闭合的定向基本链。预期维数为零时只用非空性。[LinkBall.lean](Braiding/LinkBall.lean) 的 `BallLinks` 要求球本身可缩，其他正维链环可缩或为上述三角剖分球面，零维情形仍只用非空性。`ball_links_of_realization` 允许对可缩的部分直接提供到闭单位球的同胚。这里显式列出所用的几何数据，尚未从一个统一的 PL 球面或 PL 球定义导出整套数据。

- [LadderSimplex.lean](Braiding/LadderSimplex.lean) 的 `simplex_detect` 和 `class_zero_of_simplex` 证明任取一个 $p$ 维单形，若其整张流表为零，便可消去全局流，并在该单形的每个余维一面上取零装饰。`class_eq_of_simplex` 将结论推广到两张表。
- [LadderBall.lean](Braiding/LadderBall.lean) 的 `ball` 对以保序顶点嵌入给出的球 $D$，由 $j|_D=0$ 推出存在归一化局域 $\lambda$，同时满足 $\lambda|_D=0$ 和 $j+b^\lambda=0$。
- [LadderTest.lean](Braiding/LadderTest.lean) 的 `class_eq_iff_on` 证明两个全局解同类，当且仅当能在指定的一个 $p$ 维单形上用局域装饰使它们一致。只需检验这个单形上的等式，装饰仍以全局局域函数族给出。

### 分类同构和论文指定的映射

1. [Ladder.lean](Braiding/Ladder.lean) 用 $C^n(X;G),\ldots,C^0(X;G),G$ 构造增广复形。[TimeFree.lean](Braiding/TimeFree.lean) 用含第一个时间顶点的面给出独立坐标。[TimeSpace.lean](Braiding/TimeSpace.lean) 和 [LinkSphere.lean](Braiding/LinkSphere.lean) 将支撑在给定顶点集上的正合性化到链环。[LadderCone.lean](Braiding/LadderCone.lean) 在每个非空空间面上构造时间锥。[LadderCaps.lean](Braiding/LadderCaps.lean) 的 `common` 和 [TimeAug.lean](Braiding/TimeAug.lean) 将公共变量识别为 $K(G,q)$。这样就证明了 [Descent.lean](Braiding/Descent.lean) 的分类所需的正合性与增广条件。
2. [TimeLift.lean](Braiding/TimeLift.lean) 递归构造各阶分量并证明它们满足 Stokes 等式。[LadderExplicit.lean](Braiding/LadderExplicit.lean) 的 `classification_mk` 和 `normal_form` 证明该锥构造给出分类同构的显式代表，每个解与某个这样的代表只差一个归一化装饰。[LadderNormalized.lean](Braiding/LadderNormalized.lean) 的 `normalized_classification` 进一步证明可以选取旧库 $K(G,q)$ 上的归一化余循环，且代表同一个流的所有余循环恰好相差余边界。定向约定封装在 Lean 的同构内部。
3. [PrismIntegral.lean](Braiding/PrismIntegral.lean) 对实际 $K(G,q)$ 上的函数按阶梯剖分计算区间积分。用 $I_\nu(a,b)$ 表示初末原函数为 $a,b$ 的积分。在 $A=-d_Xv$ 上，附录两个积分之差写成 $I_\nu(-v,z)-I_\nu(-v,0)$。[PrismFlow.lean](Braiding/PrismFlow.lean) 的 `readout_eq` 用闭平移将第一项化为 $I_\nu(-(v+z),0)$。`laws` 由逐单形的局域性、端点差和 [Stokes 公式](Braiding/PrismInterval.lean) 推出全部三条流方程。这一步对任意有限有序复形成立。
4. [PrismChange.lean](Braiding/PrismChange.lean) 的 `decoration` 确定更换余循环代表引起的装饰。[PrismMap.lean](Braiding/PrismMap.lean) 的 `cylinder` 和 `cylinder_mk` 证明两个积分之差在上同调类上给出良定义的加法同态。

### 附录棱柱积分与分类同构的识别

[PrismIdentification.lean](Braiding/PrismIdentification.lean) 中的 `Interval.cylinder_eq_classification` 给出两个加法映射的等式。`sphereIntegralIso` 以附录的区间积分映射作为同构的正向映射。`sphereIntegralIso_mk` 和 `cycleFlow_apply` 分别给出商类和逐单形上的公式。这个识别适用于任意余循环，包含正文选取的归一化余循环。

证明使用了下面三步。

1. 在区间棱柱上添加一个原函数为零的锥顶。[PrismHead.lean](Braiding/PrismHead.lean) 和 [PrismApex.lean](Braiding/PrismApex.lean) 用锥的边界公式给出一个局域装饰，其值是带锥顶的棱柱积分减去零输入的读数。原流与单顶点锥给出的流之差，正是这个装饰产生的流。锥顶所用的辅助顶点可任取。
2. 对每个时间单形和空间单形作有序连接（join）。[JoinField.lean](Braiding/JoinField.lean) 的 `field_good` 从时间标签相容性证明连接上的场闭合。[JoinEval.lean](Braiding/JoinEval.lean) 和 [JoinTable.lean](Braiding/JoinTable.lean) 的 `Encoding.mixed` 将连接的边界分成时间、空间两项，推出全部混合 Stokes 等式。[PrismCoordinates.lean](Braiding/PrismCoordinates.lean) 逐面计算锥上的场。[JoinEnds.lean](Braiding/JoinEnds.lean) 的 `finish` 和 `base` 验证纯时间端读出公共余循环，单个时间顶点端读出第一步的锥。
3. [PrismDescent.lean](Braiding/PrismDescent.lean) 将这些分量送入下降同构。`Interval.cylinder_class` 对每个余循环完成比较，`integral_decoration` 给出同时适用于所有单形的归一化局域装饰。最终的同构定理无需额外提供高阶 Stokes 等式或单形比较假设。

**与旧版 Lean 约定的关系**。旧版直接读取增广项的 $G$ 坐标。按有序连接的边界计算，该坐标在某些次数要先取逆，再代入余循环。[LadderCaps.lean](Braiding/LadderCaps.lean) 的 `joinTop` 将这个选择固定在输入场上。一般余循环对场未必线性，因此不能一概把取逆移到输出的 $Q$ 上。[JoinOrientation.lean](Braiding/JoinOrientation.lean) 保留旧映射 `rawClassification`。`classification_raw` 和 `orientCycle_twice` 分别证明新旧映射的精确换算和换算的可逆性。论文的积分公式保持原样。

### 同构的自然性

固定 $q=n+1$、$p=d-m=r+1$。记上述棱柱同构为 $I_{X,G,Q}$。取群同态 $\varphi:G'\to G$ 和 $\psi:Q\to Q'$。在流表上，先将 $v,z$ 的系数逐项送入 $G$，再把读数送入 $Q'$，即

$$
j'(v,z)(\sigma)=\psi\big(j(\varphi v,\varphi z)(\sigma)\big).
$$

[PrismNaturalFlow.lean](Braiding/PrismNaturalFlow.lean) 证明这一定义保持流方程与局域装饰，因而诱导商群同态 $F_{\varphi,\psi}$。[PrismNaturalCohomology.lean](Braiding/PrismNaturalCohomology.lean) 在上同调上构造 $H_{\varphi,\psi}$，两边均已验证恒等律与复合律。[PrismNaturalDK.lean](Braiding/PrismNaturalDK.lean) 验证逐坐标作用与 Dold–Kan 函子给出的作用一致，并保持归一化。[PrismNaturalIntegral.lean](Braiding/PrismNaturalIntegral.lean) 先在单个棱柱上比较积分，再由 [PrismNatural.lean](Braiding/PrismNatural.lean) 的 `sphereIntegralIso_natural` 和 `sphereIntegralIso_symm_natural` 得到

$$
 F_{\varphi,\psi}\circ I_{X,G,Q}=I_{X,G',Q'}\circ H_{\varphi,\psi},\qquad
 I_{X,G',Q'}^{-1}\circ F_{\varphi,\psi}=H_{\varphi,\psi}\circ I_{X,G,Q}^{-1}.
$$

空间变量也可比较。[PrismSpatialIntegral.lean](Braiding/PrismSpatialIntegral.lean) 证明任意保序单纯嵌入 $f:X\hookrightarrow Y$ 下的逐单形棱柱公式。[PrismSpatial.lean](Braiding/PrismSpatial.lean) 直接在流表上构造拉回，证明它保持局域装饰，并在商上满足恒等律和复合律。若 $X,Y$ 均满足同维球面的链环条件，则 `sphereIntegralIso_pullback` 证明 $f^* I_{Y,G,Q}=I_{X,G,Q}$，`sphereIntegralIso_symm_pullback` 给出逆向等式。这里的空间映射包括保序重标记。

## 检查方法

在仓库根目录运行以下命令。Lean 版本由 `lean-toolchain` 指定，Mathlib 版本由 `lake-manifest.json` 锁定。

```sh
lake build Braiding
lake env lean Braiding.lean
```

[验证记录](verification.txt) 列出 197 个声明的公理依赖。记录首部的 `formalization` 提交号指向本仓库中原有的 [严格路径模型与球面输运库](https://github.com/HanyuXue2002/statistical-process-lean/tree/eb1f7ddb18a8e6eac02e5eb6a7cdf15f7a9c814a)。新证明通过本仓库内的模块直接引用它。

在 PowerShell 中也可以运行 [build.ps1](build.ps1) 构建两个库，并逐项核对公理清单。检查只允许 `propext`、`Classical.choice` 和 `Quot.sound`。定理显式列出的输入条件仍须满足。
