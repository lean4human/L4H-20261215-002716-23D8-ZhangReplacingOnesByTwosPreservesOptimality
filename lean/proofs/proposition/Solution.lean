-- trureturing-ref: 81fb11e8b3b1edbf079cbf7d61d327f6af70383e
import Target
import D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5

open D5.S3.Arith.Congruence.KumarPengTranModularComplexity (Expr)
open D5.S3.Arith.Congruence.ZhangLComplexityEventualStability (value complexity)
open D5.S3.Arith.Congruence.IntegerComplexity.ZhangQuestion5
  (additiveOnes respectsAdditiveBlockLimit question5_refuted)

private def copyExpr : Expr → ZhangReplacementExpr
  | .x => .x
  | .add left right => .add (copyExpr left) (copyExpr right)
  | .mul left right => .mul (copyExpr left) (copyExpr right)

private theorem copyExpr_surjective : Function.Surjective copyExpr := by
  intro e
  induction e with
  | x => exact ⟨Expr.x, rfl⟩
  | add left right ihLeft ihRight =>
    obtain ⟨upLeft, hLeft⟩ := ihLeft
    obtain ⟨upRight, hRight⟩ := ihRight
    exact ⟨Expr.add upLeft upRight, by simp only [copyExpr, hLeft, hRight]⟩
  | mul left right ihLeft ihRight =>
    obtain ⟨upLeft, hLeft⟩ := ihLeft
    obtain ⟨upRight, hRight⟩ := ihRight
    exact ⟨Expr.mul upLeft upRight, by simp only [copyExpr, hLeft, hRight]⟩

private theorem copyExpr_leaves (e : Expr) :
    zhangReplacementLeaves (copyExpr e) = e.leaves := by
  induction e <;> simp_all only [copyExpr, zhangReplacementLeaves, Expr.leaves]

private theorem copyExpr_value (base : ℕ) (e : Expr) :
    zhangReplacementValue base (copyExpr e) = value base e := by
  induction e <;> simp_all only [copyExpr, zhangReplacementValue, value]

private theorem copyExpr_additiveOnes (e : Expr) :
    zhangReplacementAdditiveOnes (copyExpr e) = additiveOnes e := by
  induction e <;> simp_all only [copyExpr, zhangReplacementAdditiveOnes, additiveOnes]

private theorem copyExpr_respectsLimit (e : Expr) :
    zhangReplacementRespectsLimit (copyExpr e) = respectsAdditiveBlockLimit e := by
  induction e <;> simp_all only [copyExpr, zhangReplacementRespectsLimit,
    respectsAdditiveBlockLimit, copyExpr_additiveOnes]

private theorem replacementComplexity_eq (base n : ℕ) :
    zhangReplacementComplexity base n = complexity base n := by
  unfold zhangReplacementComplexity complexity
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro k
  change (∃ e : ZhangReplacementExpr,
    zhangReplacementLeaves e = k ∧ zhangReplacementValue base e = n) ↔
      (∃ e : Expr, e.leaves = k ∧ value base e = n)
  constructor
  · rintro ⟨e, hLeaves, hValue⟩
    obtain ⟨upstream, hCopy⟩ := copyExpr_surjective e
    exact ⟨upstream,
      by rw [← copyExpr_leaves upstream, hCopy, hLeaves],
      by rw [← copyExpr_value base upstream, hCopy, hValue]⟩
  · rintro ⟨e, hLeaves, hValue⟩
    exact ⟨copyExpr e, (copyExpr_leaves e).trans hLeaves, (copyExpr_value base e).trans hValue⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply question5_refuted
  intro n e hPositive hAdmissible
  obtain ⟨hValue, hLeaves, hLimit⟩ := hAdmissible
  have hCopy : zhangReplacementAdmissible n (copyExpr e) := by
    unfold zhangReplacementAdmissible
    rw [copyExpr_value, copyExpr_leaves, replacementComplexity_eq, copyExpr_respectsLimit]
    exact ⟨hValue, hLeaves, hLimit⟩
  simpa only [copyExpr_value, replacementComplexity_eq] using
    hTarget n (copyExpr e) hPositive hCopy
