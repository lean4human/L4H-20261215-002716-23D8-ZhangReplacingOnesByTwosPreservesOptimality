import Mathlib

inductive ZhangReplacementExpr where
  | x : ZhangReplacementExpr
  | add : ZhangReplacementExpr → ZhangReplacementExpr → ZhangReplacementExpr
  | mul : ZhangReplacementExpr → ZhangReplacementExpr → ZhangReplacementExpr

def zhangReplacementLeaves : ZhangReplacementExpr → ℕ
  | .x => 1
  | .add left right => zhangReplacementLeaves left + zhangReplacementLeaves right
  | .mul left right => zhangReplacementLeaves left + zhangReplacementLeaves right

def zhangReplacementValue (base : ℕ) : ZhangReplacementExpr → ℕ
  | .x => base
  | .add left right => zhangReplacementValue base left + zhangReplacementValue base right
  | .mul left right => zhangReplacementValue base left * zhangReplacementValue base right

noncomputable def zhangReplacementComplexity (base n : ℕ) : ℕ :=
  sInf {k | ∃ e : ZhangReplacementExpr,
    zhangReplacementLeaves e = k ∧ zhangReplacementValue base e = n}

/-- Count literal leaves reached from the root through additions. -/
def zhangReplacementAdditiveOnes : ZhangReplacementExpr → ℕ
  | .x => 1
  | .add left right => zhangReplacementAdditiveOnes left + zhangReplacementAdditiveOnes right
  | .mul _ _ => 0

/-- Check the limit on literal ones in every additive block. -/
def zhangReplacementRespectsLimit : ZhangReplacementExpr → Bool
  | .x => true
  | .add left right =>
    decide (zhangReplacementAdditiveOnes left + zhangReplacementAdditiveOnes right ≤ 3) &&
      zhangReplacementRespectsLimit left && zhangReplacementRespectsLimit right
  | .mul left right => zhangReplacementRespectsLimit left && zhangReplacementRespectsLimit right

def zhangReplacementAdmissible (n : ℕ) (e : ZhangReplacementExpr) : Prop :=
  zhangReplacementValue 1 e = n ∧
    zhangReplacementLeaves e = zhangReplacementComplexity 1 n ∧
    zhangReplacementRespectsLimit e = true

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (e : ZhangReplacementExpr),
    0 < n → zhangReplacementAdmissible n e →
    zhangReplacementComplexity 2 (zhangReplacementValue 2 e) = zhangReplacementComplexity 1 n
