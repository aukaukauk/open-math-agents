import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic

/-!
The finite step R1.H1 of the weaker variant of Erdős problem 366 asks for
consecutive 3-full integers with the smaller one between 1 and 100000.

https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker.R1.H1
-/

namespace Erdos366Finite

private theorem cube_minFac_dvd {n : ℕ} (hn : 1 < n) (h : Nat.Full 3 n) :
    n.minFac ^ 3 ∣ n :=
  h _ (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private theorem minFac_mem {n : ℕ} (hn : 1 < n) (hb : n ≤ 100001)
    (h : Nat.Full 3 n) : n.minFac ∈ primes := by
  have hpow := Nat.le_of_dvd (by omega : 0 < n) (cube_minFac_dvd hn h)
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  generalize n.minFac = p at *
  have bound : p ≤ 46 := by
    by_contra! hh
    have : 47 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hh 3
    omega
  interval_cases p <;> norm_num [primes] at *

-- Only multiples of a small prime cube can be 3-full. Of these candidates
-- we only need check pairs for which the even member is divisible by eight.
private def test (n : ℕ) : Bool :=
  (n % 8 != 0 && (n + 1) % 8 != 0) ||
    !decide (Nat.Full 3 n ∧ Nat.Full 3 (n + 1))

private theorem test_spec {n : ℕ} (hn : 0 < n)
    (h : Nat.Full 3 n) (hs : Nat.Full 3 (n+1)) : test n = false := by
  have even_cube {m : ℕ} (hm : 0 < m) (hf : Nat.Full 3 m) (he : m % 2 = 0) :
      m % 8 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (hf 2 (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_iff_mod_eq_zero.mpr he, by omega⟩))
  rcases (show n % 2 = 0 ∨ (n+1) % 2 = 0 by omega) with he | he
  · simp [test, even_cube hn h he, h, hs]
  · simp [test, even_cube (by omega) hs he, h, hs]

-- The first member of a pair suffices to index it. Use the odd member,
-- since multiples of odd prime cubes are substantially sparser.
private def checkPrime (p : ℕ) : Bool :=
  (List.range (100001 / p ^ 3 + 1)).all fun k =>
    let m := p ^ 3 * k
    (m % 2 == 0 || (test (m - 1) && test m))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem certificate : primes.all checkPrime = true := by decide +kernel

/-- No pair meets the finite bound in the platform's reduction. -/
theorem disproof :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1) := by
  rintro ⟨n, hn, hb, h, hs⟩
  have htest := test_spec hn h hs
  have odd_member {m : ℕ} (hm : 1 < m) (hm' : m ≤ 100001) (ho : m % 2 = 1)
      (hf : Nat.Full 3 m) : test (m-1) = true ∧ test m = true := by
    obtain ⟨k, hk⟩ := cube_minFac_dvd hm hf
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hkbound : k ≤ 100001 / m.minFac ^ 3 := by
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
      rwa [Nat.mul_comm k _, ← hk]
    have hall := List.all_eq_true.mp certificate _ (minFac_mem hm hm' hf)
    have hv := List.all_eq_true.mp hall k (List.mem_range.mpr (by omega))
    simpa [← hk, ho] using hv
  rcases (show n = 1 ∨ (1 < n ∧ n % 2 = 1) ∨ (n + 1) % 2 = 1 by omega) with rfl | ho | ho
  · exact (by decide +kernel : ¬Nat.Full 3 2) hs
  · simpa [htest] using (odd_member ho.1 (by omega) ho.2 h).2
  · simpa [htest] using (odd_member (by omega) (by omega) ho hs).1

end Erdos366Finite

#print axioms Erdos366Finite.disproof
