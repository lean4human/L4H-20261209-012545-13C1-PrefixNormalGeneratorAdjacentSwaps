import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-- Count the ones of a binary word in the zero-based window [start, start + len). -/
def PrefixNormalAdjacentSwaps.count (ones : Finset ℕ) (start len : ℕ) : ℕ :=
  (ones ∩ Finset.Ico start (start + len)).card

open PrefixNormalAdjacentSwaps

/-- Every factor has at most as many ones as the prefix of the same length. -/
def PrefixNormalAdjacentSwaps.PrefixNormal (n : ℕ) (ones : Finset ℕ) : Prop :=
  ∀ start len : ℕ, start + len ≤ n → count ones start len ≤ count ones 0 len

/-- A permutation of the positions is valid if all n + 1 flip states are prefix normal.
The suffix after t flips lists precisely the positions still occupied by ones. -/
def PrefixNormalAdjacentSwaps.Generator (n : ℕ) (order : List ℕ) : Prop :=
  order.Perm (List.range n) ∧
    ∀ t : ℕ, t ≤ n → PrefixNormal n (order.drop t).toFinset

/-- A factor of the word just before the two flips that obstructs a descending swap.
In zero-based coordinates the paper's length bounds become b < len ≤ a. -/
def PrefixNormalAdjacentSwaps.ObstructingFactor (n : ℕ) (before : Finset ℕ) (a b : ℕ) : Prop :=
  ∃ start len : ℕ, start + len ≤ n ∧
    (start ≤ a ∧ a < start + len) ∧ ¬ (start ≤ b ∧ b < start + len) ∧
    b < len ∧ len ≤ a ∧ count before 0 len ≤ count before start len

/-- Adamson, Dudey, Fleischmann and Huch, Theorem 20 (arXiv:2508.19619v1). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (x y : List ℕ) (a b : ℕ),
    PrefixNormalAdjacentSwaps.Generator n (x ++ a :: b :: y) →
    (¬ PrefixNormalAdjacentSwaps.Generator n (x ++ b :: a :: y) ↔
      b < a ∧ PrefixNormalAdjacentSwaps.ObstructingFactor n (a :: b :: y).toFinset a b)
