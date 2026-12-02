import Mathlib

/-!
# Contact conformations of self-avoiding lattice walks

Source: https://mathoverflow.net/questions/22067 (Hooked, 2010).
The author asks for bounds, and supplies examples in dimension two. As in the
examples, the length counts visited sites, including the origin. Contact sets
record all nonconsecutive nearest-neighbour pairs, labelled by their times.
The five-site correction also appears in Douglas S. Stones's answer to the post.
An earlier formalization by @unbowedgod (PR #155598) considered the five- and
six-site cases. Here the same contact relation is defined in every dimension.
-/

namespace OMA.S_mo_22067

abbrev Direction (d : ℕ) := Fin d × Bool

/-- A lattice step adds either +1 or -1 on exactly one coordinate. -/
def increment {d : ℕ} (u : Direction d) (j : Fin d) : ℤ :=
  if j = u.1 then (if u.2 then 1 else -1) else 0

/-- Position after the first i steps, with the starting point at the origin. -/
def position {m d : ℕ} (w : Fin m → Direction d) : ℕ → Fin d → ℤ
  | 0 => 0
  | i + 1 => position w i + if h : i < m then increment (w ⟨i, h⟩) else 0

/-- Record all contacting pairs (i,j), in increasing order of time. -/
def contacts {m d : ℕ} (w : Fin m → Direction d) : Finset (Fin (m+1) × Fin (m+1)) :=
  Finset.univ.filter fun ij => ij.1.val + 1 < ij.2.val ∧
    ∃ u : Direction d, position w ij.1.val + increment u = position w ij.2.val

/-- The number of distinct contact sets realized by a self-avoiding walk with m+1 sites. -/
def count (m d : ℕ) : ℕ :=
  ((Finset.univ.filter fun w : Fin m → Direction d =>
    Function.Injective (fun i : Fin (m+1) => position w i.val)).image contacts).card

/-- The number of conformations grows exponentially in the number of sites for every fixed
dimension at least two. The first square-lattice counts with 4, 5 and 6 sites are included. -/
theorem main :
    (∀ m d : ℕ, count m d ≤ (2*d)^m) ∧
    (∀ m d : ℕ, 2 ≤ d → 2^(m/5) ≤ count m d) ∧
    count 3 2 = 2 ∧ count 4 2 = 3 ∧ count 5 2 = 8 := by
  sorry

end OMA.S_mo_22067
