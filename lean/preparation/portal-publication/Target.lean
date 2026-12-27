import Mathlib

open scoped BigOperators
def routColumnStochastic (s : Fin 5 → Fin 3 → ℝ) : Prop :=
  (∀ a i, 0 ≤ s a i) ∧ ∀ i, (∑ a : Fin 5, s a i) = 1

def routLatentLaw (l : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ l i j) ∧ (∑ i : Fin 3, ∑ j : Fin 3, l i j) = 1

def routSameMapProbability (s : Fin 5 → Fin 3 → ℝ)
    (l : Fin 3 → Fin 3 → ℝ) (a b : Fin 5) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, s a i * l i j * s b j

/-- The common-map joint pushforward in v2 Eqs. (39)–(41). -/
def wishpool_target_prop : Prop :=
  ∀ (s : Fin 5 → Fin 3 → ℝ) (l : Fin 3 → Fin 3 → ℝ),
    routColumnStochastic s → routLatentLaw l →
      (∀ a b, routSameMapProbability s l a b =
        ((Matrix.of s * Matrix.of l) *
          Matrix.transpose (Matrix.of s)) a b) ∧
      (∀ a b, 0 ≤ routSameMapProbability s l a b) ∧
      (∑ a : Fin 5, ∑ b : Fin 5, routSameMapProbability s l a b) = 1
