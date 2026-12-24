# LVO-Retarget 论文与 Lean 证明对照

本表对应 [lvo-retarge-humanized.tex](../lvo-retarge-humanized.tex) 的 Convergence Analysis。新版论文的声明位于 `LVO.Paper` 命名空间。旧版本的辅助引理保留，表中列出的是本稿的核对入口。

| 论文 | Lean 声明 | 验证内容 |
| --- | --- | --- |
| 引理 1 `lem:model_error_bounds` | [`model_error_bounds`](MathProject/Accuracy.lean) | 违约模型的连续可微性、凸性、零步处的一阶一致性，跟踪目标及其模型的一阶一致性，两项一致的二阶误差界，及 Jacobian 算子范数平方之和给出的 Lipschitz 界。`Residual.of_lipschitz_jacobian` 从紧致性给出统一的函数值和 Jacobian 界。 |
| 引理 2 `lem:fw_gap_properties` | [`Model.fw`](MathProject/LocalModel.lean)、[`Box.gap_eq` 与 `Box.gap_linear_scan`](MathProject/BoxGap.lean) | 在关节限位裁剪后的信赖域盒上，坐标公式取得线性最大值，且夹住模型次优差。梯度和区间端点给定后，一趟扫描恰好访问每个坐标一次，对应实数运算模型下的 O(n)。 |
| 定理 1 `thm:alm_convergence` | [`alm_convergence`](MathProject/ALM.lean) | 在固定外层迭代的精确 ALM 下，位移收敛、跟踪步收敛以及以初始乘子到整个次梯度解集的距离表示的最佳迭代界。第 (iv) 项从归一化间隙测试导出返回步的模型次优差界。内部索引 `j + 1` 对应论文中的 `i = 1,…,N`。 |
| 引理 3 `lem:violation_summability` | [`History.violation_summability` 与 `History.violation_count`](MathProject/Dynamics.lean) | 违约量非增并收敛，违约接受模式的半径幂和受望远镜下降量控制，以及固定正阈值以上的接受次数及其基数界。 |
| 引理 4 `lem:long_rejection_blocks` | [`History.long_rejection_blocks` 与 `History.block_radius`](MathProject/Dynamics.lean) | 构造长度趋于无穷的两两不交拒绝区间，端点半径按区间内的收缩次数衰减至零。证明先排除半径在任何尾部有正下界，再利用接受后的重置下界构造区间，覆盖接受步有限和无限两种情形。 |
| 引理 5 `lem:rejected_step_bound` | [`rejected_step_bound` 与 `predicted_violation_lower_bound`](MathProject/Rejection.lean)、[`outer_gap_relation`](MathProject/BoxGap.lean) | 由全局盒到步长盒的缩放、局部模型下降界、内层间隙测试和违约接受失败得到同一显式驻点间隙上界。 |
| 定理 2 `thm:outer_convergence` | [`Run.Rules.outer_convergence` 与 `Run.Rules.endpoint_bound`](MathProject/Outer.lean) | 拒绝区间存在，任意此类长区间序列的端点半径及间隙趋零，端点间隙有显式几何上界，且全序列间隙下极限为零。端点序列存在聚点，每个此类聚点满足盒约束法锥驻点条件。 |

## 假设与适用范围

- [`Box.trust`](MathProject/BoxGap.lean) 实现关节限位与无穷范数信赖域的交。残差空间和误差估计使用欧氏范数。
- [`Run.Rules`](MathProject/Outer.lean) 写入论文的违约接受和目标接受判据、接受后的扩张上限及重置下限，以及拒绝后保持构型并收缩半径的规则。长拒绝区间只需这些更新给出的不等式。
- 外层证明显式要求使用间隙界的拒绝步满足归一化 Frank–Wolfe 测试。达到内层预算上限且未满足该测试的步骤不受这个结论覆盖。内层收敛及速率以增广拉格朗日子问题的精确求解和正的惩罚下界为前提。
- 连续模型使用有限维实向量残差和 Jacobian Lipschitz 条件。实际机器人运动学、浮点求解器、内层迭代上限以及惩罚更新实现未作程序级验证。

## 原稿勘误建议

本次保留 `.tex` 原文。形式化中采用以下有证明支撑的公式，建议排版时同步修正。

1. 式 `eq:theta_gradient` 前的说明宜写成：平方正部函数 t ↦ ½(max(t, 0))² 在零点也可微，其导数为 max(t, 0)。正部函数自身在零点不可微。
2. 引理 2 证明中从坐标最小值代入后的第一行，wᵢ < 0 时的 uᵢ 项应为 **+[−wᵢ]₊uᵢ**。引理中的最终坐标公式正确。
3. 定理 2 宜在定理陈述中显式纳入归一化间隙测试的适用条件，与该小节开头对超预算返回步的限制一致。
