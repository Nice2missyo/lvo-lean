# LVO-Retarget 的 Lean 4 形式化

[论文与 Lean 证明对照](SUMMARY.md) 列出当前稿件的五条引理、两条定理、模型假设和适用范围。新版证明位于 `LVO.Paper` 命名空间。项目入口 `MathProject.lean` 同时导入新版证明和原有辅助模块。

## 构建与验证

在此目录下使用 `lean-toolchain` 固定的 Lean 4.34.0 和 Lake 清单中的 Mathlib 版本。

```bash
lake build
lake build MathProject.Verify
```

验证模块打印七条论文结果的传递公理依赖，并检查所导入的全部项目声明。检查仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
