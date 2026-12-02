import OMAStatements.S_mo_22067
open OMA.S_mo_22067

namespace ConformationBounds

/- Each five-step block is a path from (0,0) to (3,0). Before its endpoint it
lies in the strip 0 ≤ x < 3. The bit selects between two such paths: the start
and fourth vertex are adjacent exactly on the true path. Concatenating the
blocks translates them into disjoint strips, so bits can be read independently. -/
private def lx (b : Bool) : Fin 5 → ℕ :=
  if b then ![0, 0, 1, 1, 2] else ![0, 1, 1, 2, 2]
private def ly (b : Bool) : Fin 5 → ℕ :=
  if b then ![0, 1, 1, 0, 0] else ![0, 0, 1, 1, 0]
private def afterX (b : Bool) (r : Fin 5) : ℕ := if r = 4 then 3 else lx b (r+1)
private def afterY (b : Bool) (r : Fin 5) : ℕ := if r = 4 then 0 else ly b (r+1)

private theorem smallStep : ∀ (b : Bool) (r : Fin 5),
    (afterX b r = lx b r + 1 ∧ afterY b r = ly b r) ∨
    (afterX b r = lx b r ∧ afterY b r = ly b r + 1) ∨
    (afterX b r = lx b r ∧ ly b r = afterY b r + 1) := by decide
private theorem smallX : ∀ b r, lx b r < 3 := by decide
private theorem smallInj : ∀ b r s, lx b r = lx b s → ly b r = ly b s → r = s := by decide
private theorem starts (b : Bool) : lx b 0 = 0 ∧ ly b 0 = 0 := by cases b <;> decide

private def phase (i : ℕ) : Fin 5 := ⟨i%5, by omega⟩
private def px (bits : ℕ → Bool) (i : ℕ) := 3*(i/5) + lx (bits (i/5)) (phase i)
private def py (bits : ℕ → Bool) (i : ℕ) := ly (bits (i/5)) (phase i)

private theorem nextXY (bits : ℕ → Bool) (i : ℕ) :
    px bits (i+1) = 3*(i/5) + afterX (bits (i/5)) (phase i) ∧
    py bits (i+1) = afterY (bits (i/5)) (phase i) := by
  by_cases h : i%5 = 4
  · have he : phase i = 4 := Fin.ext h
    have he' : phase (i+1) = 0 := Fin.ext (by simp only [phase]; omega)
    have hdiv : (i+1)/5 = i/5 + 1 := by omega
    simp [px, py, he, he', hdiv, afterX, afterY, (starts _).1, (starts _).2, Nat.mul_add]
  · have he : phase i ≠ 4 := fun e => h (congrArg Fin.val e)
    have he' : phase (i+1) = phase i + 1 := by
      apply Fin.ext
      change (i+1)%5 = (i%5+1)%5
      omega
    have hdiv : (i+1)/5 = i/5 := by omega
    simp [px, py, he, he', hdiv, afterX, afterY]

private def lift {d : ℕ} (x y : ℕ) (j : Fin d) : ℤ :=
  if j.val = 0 then x else if j.val = 1 then y else 0
private def axisX {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩
private def axisY {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

private theorem lift_right {d : ℕ} (hd : 2 ≤ d) (x y : ℕ) :
    lift x y + increment (axisX hd, true) = lift (x+1) y := by
  funext j
  by_cases h : j.val = 0
  · have he : j = axisX hd := Fin.ext h
    simp [he, lift, axisX, increment]
  · have he : j ≠ axisX hd := fun e => h (congrArg Fin.val e)
    simp [lift, increment, h, he]

private theorem lift_up {d : ℕ} (hd : 2 ≤ d) (x y : ℕ) :
    lift x y + increment (axisY hd, true) = lift x (y+1) := by
  funext j
  by_cases h : j.val = 1
  · have he : j = axisY hd := Fin.ext h
    simp [he, lift, axisY, increment]
  · have he : j ≠ axisY hd := fun e => h (congrArg Fin.val e)
    simp [lift, increment, h, he]

private theorem lift_down {d : ℕ} (hd : 2 ≤ d) (x y : ℕ) :
    lift x (y+1) + increment (axisY hd, false) = lift x y := by
  funext j
  by_cases h : j.val = 1
  · have he : j = axisY hd := Fin.ext h
    simp [he, lift, axisY, increment]
  · have he : j ≠ axisY hd := fun e => h (congrArg Fin.val e)
    simp [lift, increment, h, he]

private def point {d : ℕ} (bits : ℕ → Bool) (i : ℕ) : Fin d → ℤ := lift (px bits i) (py bits i)

private theorem adjacent {d : ℕ} (hd : 2 ≤ d) (bits : ℕ → Bool) (i : ℕ) :
    ∃ u : Direction d, point bits i + increment u = point bits (i+1) := by
  obtain ⟨nx, ny⟩ := nextXY bits i
  rcases smallStep (bits (i/5)) (phase i) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨(axisX hd, true), ?_⟩
    have ex : px bits (i+1) = px bits i + 1 := by unfold px at *; omega
    have ey : py bits (i+1) = py bits i := ny.trans hy
    simp only [point, ex, ey, lift_right]
  · refine ⟨(axisY hd, true), ?_⟩
    have ex : px bits (i+1) = px bits i := by unfold px at *; omega
    have ey : py bits (i+1) = py bits i + 1 := ny.trans hy
    simp only [point, ex, ey, lift_up]
  · refine ⟨(axisY hd, false), ?_⟩
    have ex : px bits (i+1) = px bits i := by unfold px at *; omega
    have ey : py bits i = py bits (i+1) + 1 := hy.trans (congrArg (· + 1) ny.symm)
    simp only [point, ex]
    nth_rw 1 [ey]
    exact lift_down hd _ _



private noncomputable def word {m d : ℕ} (hd : 2 ≤ d) (bits : ℕ → Bool) : Fin m → Direction d :=
  fun i => (adjacent hd bits i.val).choose

private theorem realizes {m d : ℕ} (hd : 2 ≤ d) (bits : ℕ → Bool) {i : ℕ} (hi : i ≤ m) :
    position (word (m := m) hd bits) i = point bits i := by
  induction i with
  | zero =>
    funext j
    have hzero : phase 0 = 0 := rfl
    simp [position, point, px, py, hzero, lift, (starts _).1, (starts _).2]
  | succ i ih =>
    have h : i < m := by omega
    simp only [position, dif_pos h, ih (by omega)]
    exact (adjacent hd bits i).choose_spec

/-- Distinct blocks occupy different horizontal strips; within each block all five positions differ. -/
private theorem point_injective {d : ℕ} (hd : 2 ≤ d) (bits : ℕ → Bool) :
    Function.Injective (point (d := d) bits) := by
  intro i j eq
  have ex := congrFun eq (axisX hd)
  have ey := congrFun eq (axisY hd)
  simp [point, lift, axisX] at ex
  simp [point, lift, axisY] at ey
  have hi := smallX (bits (i/5)) (phase i)
  have hj := smallX (bits (j/5)) (phase j)
  unfold px at ex
  have blk : i/5 = j/5 := by omega
  unfold py at ey
  rw [blk] at ex ey
  have localEq := smallInj _ _ _ (Nat.add_left_cancel ex) ey
  have hmod := congrArg Fin.val localEq
  change i%5 = j%5 at hmod
  omega

private theorem word_injective {m d : ℕ} (hd : 2 ≤ d) (bits : ℕ → Bool) :
    Function.Injective (fun i : Fin (m+1) => position (word (m := m) hd bits) i.val) := by
  intro i j eq
  change position _ i.val = position _ j.val at eq
  rw [realizes hd bits (by omega), realizes hd bits (by omega)] at eq
  exact Fin.ext (point_injective hd bits eq)

private def extend {k : ℕ} (b : Fin k → Bool) (i : ℕ) : Bool :=
  if h : i < k then b ⟨i,h⟩ else false
private def beginAt {m : ℕ} (j : Fin (m/5)) : Fin (m+1) := ⟨5*j.val, by omega⟩
private def readAt {m : ℕ} (j : Fin (m/5)) : Fin (m+1) := ⟨5*j.val+3, by omega⟩

/-- The contact between times 5j and 5j+3 reads the j-th bit. -/
private theorem marker {m d : ℕ} (hd : 2 ≤ d) (b : Fin (m/5) → Bool) (j : Fin (m/5)) :
    (beginAt j, readAt j) ∈ contacts (word (m := m) hd (extend b)) ↔ b j = true := by
  have p0 : phase (5*j.val) = 0 := Fin.ext (by simp [phase])
  have p3 : phase (5*j.val+3) = 3 := Fin.ext (by simp only [phase]; omega)
  have d0 : 5*j.val/5 = j.val := by omega
  have d3 : (5*j.val+3)/5 = j.val := by omega
  have extj : extend b j.val = b j := by simp [extend, j.isLt]
  simp only [contacts, Finset.mem_filter, Finset.mem_univ, true_and, beginAt, readAt]
  have t0 : 5*j.val ≤ m := by omega
  have t3 : 5*j.val+3 ≤ m := by omega
  rw [realizes hd (extend b) t0, realizes hd (extend b) t3]
  simp only [point, px, py, p0, p3, d0, d3, extj, (starts _).1, (starts _).2, Nat.add_zero]
  cases hb : b j with
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨_, u, eq⟩
    have he := congrFun eq (axisX hd)
    change (lift (3*j.val) 0 (axisX hd) + increment u (axisX hd) =
      lift (3*j.val + 2) 1 (axisX hd)) at he
    change ((3*j.val : ℕ) : ℤ) + increment u (axisX hd) = ((3*j.val+2 : ℕ) : ℤ) at he
    push_cast at he
    have hu : increment u (axisX hd) ≤ 1 := by
      unfold increment
      split <;> first | split <;> decide | decide
    omega
  | true =>
    refine ⟨fun _ => rfl, fun _ => ⟨by omega, (axisX hd, true), ?_⟩⟩
    exact lift_right hd (3*j.val) 0

private theorem lower (m d : ℕ) (hd : 2 ≤ d) : 2^(m/5) ≤ count m d := by
  let f := fun b : Fin (m/5) → Bool => contacts (word (m := m) hd (extend b))
  have inj : Function.Injective f := by
    intro b c eq
    funext j
    have h : b j = true ↔ c j = true := by
      rw [← marker hd b j, ← marker hd c j]
      exact Iff.of_eq (congrArg (fun z => (beginAt j, readAt j) ∈ z) eq)
    cases hb : b j <;> cases hc : c j <;> simp_all
  have incl : Finset.univ.image f ⊆
      (Finset.univ.filter fun w : Fin m → Direction d =>
        Function.Injective (fun i : Fin (m+1) => position w i.val)).image contacts := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      word_injective hd (extend b)⟩, rfl⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ inj] at bound
  simpa [count] using bound

private theorem upper (m d : ℕ) : count m d ≤ (2*d)^m := by
  unfold count
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq (by simp [Direction, mul_comm])

private theorem four : count 3 2 = 2 := by decide +kernel
private theorem five : count 4 2 = 3 := by decide +kernel
private theorem six : count 5 2 = 8 := by decide +kernel

end ConformationBounds

theorem OMA.solution : type_of% @OMA.S_mo_22067.main :=
  ⟨ConformationBounds.upper, ConformationBounds.lower, ConformationBounds.four,
    ConformationBounds.five, ConformationBounds.six⟩
