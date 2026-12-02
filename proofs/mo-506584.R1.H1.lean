import OMAReductions.R_mo_506584_R1

-- Step mo-506584.R1.H1: hypothesis H1 of reduction mo-506584.R1
-- Credit: @aukaukauk

namespace OMA.P_mo_506584_R1_H1

open OMA.S_mo_506584
open Classical

private def swapWeight (w : ℕ → ℕ) (u v : ℕ) (i : ℕ) : ℕ :=
  if i = u then w v else if i = v then w u else w i

private lemma swapWeight_self (w : ℕ → ℕ) (u : ℕ) : swapWeight w u u = w := by
  funext i
  unfold swapWeight
  split_ifs with h
  · rw [h]
  · rfl

private lemma swapWeight_comm (w : ℕ → ℕ) (u v : ℕ) : swapWeight w u v = swapWeight w v u := by
  funext i
  unfold swapWeight
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hu : i = u <;> by_cases hv : i = v <;> simp_all

private lemma swapWeight_three (w : ℕ → ℕ) {u m v : ℕ} (hum : u ≠ m) (huv : u ≠ v) (hmv : m ≠ v) :
    swapWeight (swapWeight (swapWeight w m v) u m) m v = swapWeight w u v := by
  funext i
  unfold swapWeight
  by_cases hi1 : i = u <;> by_cases hi2 : i = m <;> by_cases hi3 : i = v <;>
    simp [hi1, hi2, hi3, hum, huv, hmv, hum.symm, huv.symm, hmv.symm]

private lemma row_antitone {n : ℕ} (p : Nat.Partition n) : Antitone (row p) := by
  intro i₁ i₂ h
  unfold row
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt h hj.2⟩

private lemma cells_down {n : ℕ} (p : Nat.Partition n) {i j i' j' : ℕ}
    (hc : (i, j) ∈ cells p) (hi : i' ≤ i) (hj : j' ≤ j) : (i', j') ∈ cells p := by
  unfold cells at hc ⊢
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc ⊢
  refine ⟨⟨lt_of_le_of_lt hi hc.1.1, lt_of_le_of_lt hj hc.1.2⟩, ?_⟩
  exact lt_of_le_of_lt hj (lt_of_lt_of_le hc.2 (row_antitone p hi))

private lemma cells_fst_lt {n : ℕ} {p : Nat.Partition n} (c : cells p) : c.1.1 < n := by
  have hc := c.2
  unfold cells at hc
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
  exact hc.1.1

private lemma cells_snd_lt {n : ℕ} {p : Nat.Partition n} (c : cells p) : c.1.2 < n := by
  have hc := c.2
  unfold cells at hc
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
  exact hc.1.2

private def IsSSYT {n : ℕ} (p : Nat.Partition n) (T : cells p → Fin n) : Prop :=
  (∀ c d : cells p, c.1.1 = d.1.1 → c.1.2 ≤ d.1.2 → T c ≤ T d) ∧
  (∀ c d : cells p, c.1.2 = d.1.2 → c.1.1 < d.1.1 → T c < T d)

private def HasWeight {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) (T : cells p → Fin n) : Prop :=
  ∀ x : Fin n, (Finset.univ.filter (fun c => T c = x)).card = w x

private def valAt {n : ℕ} {p : Nat.Partition n} (T : cells p → Fin n) (i j : ℕ) : Option (Fin n) :=
  if h : (i, j) ∈ cells p then some (T ⟨(i, j), h⟩) else none

private lemma valAt_eq_some_iff {n : ℕ} {p : Nat.Partition n} (T : cells p → Fin n)
    (i j : ℕ) (v : Fin n) :
    valAt T i j = some v ↔ ∃ h : (i, j) ∈ cells p, T ⟨(i, j), h⟩ = v := by
  unfold valAt
  split_ifs with h
  · simp [h]
  · simp [h]

private def isFrozenA {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n)
    (c : cells p) : Prop :=
  T c = a ∧ valAt T (c.1.1 + 1) c.1.2 = some b

private def isFrozenB {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n)
    (c : cells p) : Prop :=
  T c = b ∧ 0 < c.1.1 ∧ valAt T (c.1.1 - 1) c.1.2 = some a

private def isFreeA {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n)
    (c : cells p) : Prop :=
  T c = a ∧ ¬ isFrozenA a b T c

private def isFreeB {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n)
    (c : cells p) : Prop :=
  T c = b ∧ ¬ isFrozenB a b T c

private def isFree {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n)
    (c : cells p) : Prop :=
  isFreeA a b T c ∨ isFreeB a b T c

private noncomputable def freeACols {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) (i : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => ∃ h : (i, j) ∈ cells p, isFreeA a b T ⟨(i, j), h⟩)

private noncomputable def freeBCols {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) (i : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => ∃ h : (i, j) ∈ cells p, isFreeB a b T ⟨(i, j), h⟩)

private noncomputable def freeCols {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) (i : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => ∃ h : (i, j) ∈ cells p, isFree a b T ⟨(i, j), h⟩)

private lemma freeCols_eq_union {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) (i : ℕ) :
    freeCols a b T i = freeACols a b T i ∪ freeBCols a b T i := by
  ext j
  simp only [freeCols, freeACols, freeBCols, Finset.mem_union, Finset.mem_filter]
  unfold isFree
  constructor
  · rintro ⟨hj, h, ha | hb⟩
    · exact Or.inl ⟨hj, h, ha⟩
    · exact Or.inr ⟨hj, h, hb⟩
  · rintro (⟨hj, h, ha⟩ | ⟨hj, h, hb⟩)
    · exact ⟨hj, h, Or.inl ha⟩
    · exact ⟨hj, h, Or.inr hb⟩

private lemma disjoint_freeACols_freeBCols {n : ℕ} {p : Nat.Partition n} {a b : Fin n} (hab : a ≠ b)
    (T : cells p → Fin n) (i : ℕ) :
    Disjoint (freeACols a b T i) (freeBCols a b T i) := by
  rw [Finset.disjoint_left]
  intro j hA hB
  simp only [freeACols, freeBCols, Finset.mem_filter] at hA hB
  obtain ⟨_, _, hTa, _⟩ := hA
  obtain ⟨_, _, hTb, _⟩ := hB
  exact hab (hTa.symm.trans hTb)

private noncomputable def bkFlip {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) (c : cells p) : Fin n :=
  if isFree a b T c then
    if ((freeCols a b T c.1.1).filter (· < c.1.2)).card < (freeBCols a b T c.1.1).card then a else b
  else T c

private lemma bkFlip_apply {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) (c : cells p) :
    bkFlip a b T c = if isFree a b T c then
      if ((freeCols a b T c.1.1).filter (· < c.1.2)).card < (freeBCols a b T c.1.1).card then a else b
    else T c := rfl

private lemma card_filter_rank_lt (F : Finset ℕ) (s : ℕ) (hs : s ≤ F.card) :
    (F.filter (fun j => (F.filter (· < j)).card < s)).card = s := by
  let e : Fin F.card ≃o F := F.orderIsoOfFin rfl
  have hrank : ∀ m : Fin F.card, (F.filter (· < (e m).1)).card = m.1 := by
    intro m
    have hEq : F.filter (· < (e m).1) =
        (Finset.univ.filter (fun t : Fin F.card => t < m)).image (fun t => (e t).1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hlt⟩
        refine ⟨e.symm ⟨j, hj⟩, ?_, by simp⟩
        have hlt' : e (e.symm ⟨j, hj⟩) < e m := by
          rw [OrderIso.apply_symm_apply]
          exact Subtype.mk_lt_mk.mpr hlt
        exact e.lt_iff_lt.mp hlt'
      · rintro ⟨t, htm, rfl⟩
        exact ⟨(e t).2, e.strictMono htm⟩
    rw [hEq, Finset.card_image_of_injective]
    · have hbi : Finset.univ.filter (fun t : Fin F.card => t < m) =
          (Finset.range m.1).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) m.2⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro ht
          exact ⟨t.1, ht, rfl⟩
        · rintro ⟨k, hk, hkt⟩
          cases hkt
          exact hk
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        ext
        exact congrArg Fin.val hxy
    · intro x y hxy
      apply e.injective
      ext
      exact hxy
  have hEq2 : F.filter (fun j => (F.filter (· < j)).card < s) =
      (Finset.univ.filter (fun m : Fin F.card => m.1 < s)).image (fun m => (e m).1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hlt⟩
      refine ⟨e.symm ⟨j, hj⟩, ?_, by simp⟩
      have hr := hrank (e.symm ⟨j, hj⟩)
      rw [OrderIso.apply_symm_apply] at hr
      exact hr.symm ▸ hlt
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(e m).2, by rw [hrank m]; exact hm⟩
  rw [hEq2, Finset.card_image_of_injective]
  · have hbi : Finset.univ.filter (fun m : Fin F.card => m.1 < s) =
        (Finset.range s).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hs⟩) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hm
        exact ⟨m.1, hm, rfl⟩
      · rintro ⟨k, hk, hkm⟩
        cases hkm
        exact hk
    rw [hbi, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      ext
      exact congrArg Fin.val hxy
  · intro x y hxy
    apply e.injective
    ext
    exact hxy

private lemma bkFlip_mem_pair_iff {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (T : cells p → Fin n) (c : cells p) :
    (bkFlip a b T c = a ∨ bkFlip a b T c = b) ↔ (T c = a ∨ T c = b) := by
  unfold bkFlip
  split_ifs with hf hr
  · simp only [true_or, true_iff]
    rcases hf with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · simp only [or_true, true_iff]
    rcases hf with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rfl

private lemma bkFlip_eq_self_of_not_pair {n : ℕ} {p : Nat.Partition n} {a b : Fin n}
    (T : cells p → Fin n) (c : cells p) (ha : T c ≠ a) (hb : T c ≠ b) :
    bkFlip a b T c = T c := by
  unfold bkFlip
  rw [if_neg]
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact ha h
  · exact hb h

private lemma bkFlip_row_mono {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    ∀ c d : cells p, c.1.1 = d.1.1 → c.1.2 ≤ d.1.2 → bkFlip a b T c ≤ bkFlip a b T d := by
  intro a b c d hrow hcol
  have hab : a ≤ b := by show k ≤ k + 1; omega
  have hTcd : T c ≤ T d := hT.1 c d hrow hcol
  by_cases hfc : isFree a b T c
  · by_cases hfd : isFree a b T d
    · unfold bkFlip
      rw [if_pos hfc, if_pos hfd, hrow]
      have hsub : (freeCols a b T d.1.1).filter (· < c.1.2) ⊆
          (freeCols a b T d.1.1).filter (· < d.1.2) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, lt_of_lt_of_le hj.2 hcol⟩
      have hcard := Finset.card_le_card hsub
      split_ifs with h1 h2
      · exact le_rfl
      · exact hab
      · omega
      · exact le_rfl
    · have hbkc : bkFlip a b T c ≤ b := by
        unfold bkFlip
        rw [if_pos hfc]
        split_ifs
        · exact hab
        · exact le_rfl
      have hbkd : bkFlip a b T d = T d := by unfold bkFlip; rw [if_neg hfd]
      rw [hbkd]
      have hTc_ge : a ≤ T c := by
        rcases hfc with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h]; exact hab
      have hTd_ge_a : a ≤ T d := le_trans hTc_ge hTcd
      by_cases hTd_eq : T d = a
      · exfalso
        have hTc_eq : T c = a := le_antisymm (hTd_eq ▸ hTcd) hTc_ge
        have hfrzd : isFrozenA a b T d := by
          by_contra hnf
          exact hfd (Or.inl ⟨hTd_eq, hnf⟩)
        obtain ⟨_, hbelow_d⟩ := hfrzd
        rw [valAt_eq_some_iff] at hbelow_d
        obtain ⟨hd1, hTd1⟩ := hbelow_d
        have hc1 : (c.1.1 + 1, c.1.2) ∈ cells p :=
          cells_down p hd1 (by omega) hcol
        have hstrict : T c < T ⟨(c.1.1 + 1, c.1.2), hc1⟩ :=
          hT.2 c ⟨(c.1.1 + 1, c.1.2), hc1⟩ rfl (Nat.lt_succ_self _)
        have hrow1 : T ⟨(c.1.1 + 1, c.1.2), hc1⟩ ≤ T ⟨(d.1.1 + 1, d.1.2), hd1⟩ :=
          hT.1 ⟨(c.1.1 + 1, c.1.2), hc1⟩ ⟨(d.1.1 + 1, d.1.2), hd1⟩ (by simp [hrow]) hcol
        have hTc1_eq : T ⟨(c.1.1 + 1, c.1.2), hc1⟩ = b := by
          apply Fin.ext
          have h1 : k < (T ⟨(c.1.1 + 1, c.1.2), hc1⟩).1 := by
            have : a.1 < (T ⟨(c.1.1 + 1, c.1.2), hc1⟩).1 := hTc_eq ▸ hstrict
            exact this
          have h2 : (T ⟨(c.1.1 + 1, c.1.2), hc1⟩).1 ≤ k + 1 := by
            have : (T ⟨(c.1.1 + 1, c.1.2), hc1⟩).1 ≤ b.1 := hTd1 ▸ hrow1
            exact this
          dsimp [b]
          omega
        have hfrzc : isFrozenA a b T c :=
          ⟨hTc_eq, (valAt_eq_some_iff T _ _ _).mpr ⟨hc1, hTc1_eq⟩⟩
        rcases hfc with ⟨_, hnf⟩ | ⟨hcb, _⟩
        · exact hnf hfrzc
        · have hv : a.1 = b.1 := congrArg Fin.val (hTc_eq.symm.trans hcb)
          dsimp [a, b] at hv
          omega
      · have hTd_ge_b : b ≤ T d := by
          change k + 1 ≤ (T d).1
          have h1 : k ≤ (T d).1 := hTd_ge_a
          have h2 : (T d).1 ≠ k := fun heq => hTd_eq (Fin.ext heq)
          omega
        exact le_trans hbkc hTd_ge_b
  · by_cases hfd : isFree a b T d
    · have hbkc : bkFlip a b T c = T c := by unfold bkFlip; rw [if_neg hfc]
      have hbkd : a ≤ bkFlip a b T d := by
        unfold bkFlip
        rw [if_pos hfd]
        split_ifs
        · exact le_rfl
        · exact hab
      rw [hbkc]
      have hTd_le : T d ≤ b := by
        rcases hfd with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact hab
        · rw [h]
      have hTc_le_b : T c ≤ b := le_trans hTcd hTd_le
      by_cases hTc_eq : T c = b
      · exfalso
        have hTd_eq : T d = b := le_antisymm hTd_le (hTc_eq ▸ hTcd)
        have hfrzc : isFrozenB a b T c := by
          by_contra hnf
          exact hfc (Or.inr ⟨hTc_eq, hnf⟩)
        obtain ⟨_, hcpos, habove_c⟩ := hfrzc
        rw [valAt_eq_some_iff] at habove_c
        obtain ⟨hc1, hTc1⟩ := habove_c
        have hd1 : (d.1.1 - 1, d.1.2) ∈ cells p :=
          cells_down p d.2 (Nat.sub_le _ _) le_rfl
        have hstrict : T ⟨(d.1.1 - 1, d.1.2), hd1⟩ < T d :=
          hT.2 ⟨(d.1.1 - 1, d.1.2), hd1⟩ d rfl (by dsimp; omega)
        have hrow1 : T ⟨(c.1.1 - 1, c.1.2), hc1⟩ ≤ T ⟨(d.1.1 - 1, d.1.2), hd1⟩ :=
          hT.1 ⟨(c.1.1 - 1, c.1.2), hc1⟩ ⟨(d.1.1 - 1, d.1.2), hd1⟩ (by simp [hrow]) hcol
        have hTd1_eq : T ⟨(d.1.1 - 1, d.1.2), hd1⟩ = a := by
          apply Fin.ext
          have h1 : k ≤ (T ⟨(d.1.1 - 1, d.1.2), hd1⟩).1 := by
            have : a.1 ≤ (T ⟨(d.1.1 - 1, d.1.2), hd1⟩).1 := hTc1 ▸ hrow1
            exact this
          have h2 : (T ⟨(d.1.1 - 1, d.1.2), hd1⟩).1 < k + 1 := by
            have : (T ⟨(d.1.1 - 1, d.1.2), hd1⟩).1 < b.1 := hTd_eq ▸ hstrict
            exact this
          dsimp [a]
          omega
        have hfrzd : isFrozenB a b T d :=
          ⟨hTd_eq, by omega, (valAt_eq_some_iff T _ _ _).mpr ⟨hd1, hTd1_eq⟩⟩
        rcases hfd with ⟨hda, _⟩ | ⟨_, hnf⟩
        · have hv : a.1 = b.1 := congrArg Fin.val (hda.symm.trans hTd_eq)
          dsimp [a, b] at hv
          omega
        · exact hnf hfrzd
      · have hTc_le_a : T c ≤ a := by
          change (T c).1 ≤ k
          have h1 : (T c).1 ≤ k + 1 := hTc_le_b
          have h2 : (T c).1 ≠ k + 1 := fun heq => hTc_eq (Fin.ext heq)
          omega
        exact le_trans hTc_le_a hbkd
    · unfold bkFlip
      rw [if_neg hfc, if_neg hfd]
      exact hTcd

private lemma bkFlip_col_strict {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    ∀ c d : cells p, c.1.2 = d.1.2 → c.1.1 < d.1.1 → bkFlip a b T c < bkFlip a b T d := by
  intro a b c d hcol hrow
  have hab : a < b := by show k < k + 1; omega
  have hTcd : T c < T d := hT.2 c d hcol hrow
  by_cases hgap : c.1.1 + 1 = d.1.1
  · by_cases hca : T c = a
    · by_cases hdb : T d = b
      · have hfc : ¬ isFree a b T c := by
          have hfrz : isFrozenA a b T c := by
            refine ⟨hca, (valAt_eq_some_iff T _ _ _).mpr ?_⟩
            have hd_mem : (c.1.1 + 1, c.1.2) ∈ cells p := by
              rw [hgap, hcol]; exact d.2
            refine ⟨hd_mem, ?_⟩
            have hdeq : (⟨(c.1.1 + 1, c.1.2), hd_mem⟩ : cells p) = d := by
              ext
              · exact hgap
              · exact hcol
            rw [hdeq, hdb]
          rintro (⟨_, hnf⟩ | ⟨hcb, _⟩)
          · exact hnf hfrz
          · have hv : a.1 = b.1 := congrArg Fin.val (hca.symm.trans hcb)
            dsimp [a, b] at hv
            omega
        have hfd : ¬ isFree a b T d := by
          have hfrz : isFrozenB a b T d := by
            refine ⟨hdb, by omega, (valAt_eq_some_iff T _ _ _).mpr ?_⟩
            have hc_mem : (d.1.1 - 1, d.1.2) ∈ cells p := by
              have : d.1.1 - 1 = c.1.1 := by omega
              rw [this, ← hcol]; exact c.2
            refine ⟨hc_mem, ?_⟩
            have hceq : (⟨(d.1.1 - 1, d.1.2), hc_mem⟩ : cells p) = c := by
              ext
              · dsimp; omega
              · exact hcol.symm
            rw [hceq, hca]
          rintro (⟨hda, _⟩ | ⟨_, hnf⟩)
          · have hv : a.1 = b.1 := congrArg Fin.val (hda.symm.trans hdb)
            dsimp [a, b] at hv
            omega
          · exact hnf hfrz
        unfold bkFlip
        rw [if_neg hfc, if_neg hfd, hca, hdb]
        exact hab
      · have hTd_gt : b < T d := by
          show k + 1 < (T d).1
          have h1 : k < (T d).1 := by
            have : a.1 < (T d).1 := by rw [← hca]; exact hTcd
            exact this
          have h2 : (T d).1 ≠ k + 1 := fun heq => hdb (Fin.ext heq)
          omega
        have hbkd : bkFlip a b T d = T d :=
          bkFlip_eq_self_of_not_pair T d (ne_of_gt (lt_trans hab hTd_gt)) (ne_of_gt hTd_gt)
        have hbkc : bkFlip a b T c ≤ b := by
          unfold bkFlip
          split_ifs
          · exact le_of_lt hab
          · exact le_rfl
          · rw [hca]; exact le_of_lt hab
        rw [hbkd]
        exact lt_of_le_of_lt hbkc hTd_gt
    · by_cases hdb : T d = b
      · have hTc_lt : T c < a := by
          show (T c).1 < k
          have h1 : (T c).1 < k + 1 := by
            have : (T c).1 < b.1 := by rw [← hdb]; exact hTcd
            exact this
          have h2 : (T c).1 ≠ k := fun heq => hca (Fin.ext heq)
          omega
        have hbkc : bkFlip a b T c = T c :=
          bkFlip_eq_self_of_not_pair T c (ne_of_lt hTc_lt) (ne_of_lt (lt_trans hTc_lt hab))
        have hbkd : a ≤ bkFlip a b T d := by
          unfold bkFlip
          split_ifs
          · exact le_rfl
          · exact le_of_lt hab
          · rw [hdb]; exact le_of_lt hab
        rw [hbkc]
        exact lt_of_lt_of_le hTc_lt hbkd
      · have hbkc : bkFlip a b T c ≤ T c := by
          unfold bkFlip
          split_ifs with hf hr
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hca h).elim
            · rw [h]; exact le_of_lt hab
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hca h).elim
            · rw [h]
          · exact le_rfl
        have hbkd : T d ≤ bkFlip a b T d := by
          unfold bkFlip
          split_ifs with hf hr
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]
            · exact (hdb h).elim
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact le_of_lt hab
            · exact (hdb h).elim
          · exact le_rfl
        exact lt_of_le_of_lt hbkc (lt_of_lt_of_le hTcd hbkd)
  · have hd2 : (d.1.1, d.1.2) ∈ cells p := d.2
    have hm_mem : (c.1.1 + 1, c.1.2) ∈ cells p :=
      cells_down p hd2 (by omega) (by rw [hcol])
    have h1 : T c < T ⟨(c.1.1 + 1, c.1.2), hm_mem⟩ :=
      hT.2 c ⟨(c.1.1 + 1, c.1.2), hm_mem⟩ rfl (Nat.lt_succ_self _)
    have h2 : T ⟨(c.1.1 + 1, c.1.2), hm_mem⟩ < T d :=
      hT.2 ⟨(c.1.1 + 1, c.1.2), hm_mem⟩ d hcol (by dsimp; omega)
    have hdiff : (T c).1 + 2 ≤ (T d).1 := by
      have : (T c).1 < (T ⟨(c.1.1 + 1, c.1.2), hm_mem⟩).1 := h1
      have : (T ⟨(c.1.1 + 1, c.1.2), hm_mem⟩).1 < (T d).1 := h2
      omega
    by_cases hca : T c = a
    · have hTd_gt : b < T d := by
        show k + 1 < (T d).1
        have : (T c).1 = k := congrArg Fin.val hca
        omega
      have hbkd : bkFlip a b T d = T d :=
        bkFlip_eq_self_of_not_pair T d (ne_of_gt (lt_trans hab hTd_gt)) (ne_of_gt hTd_gt)
      have hbkc : bkFlip a b T c ≤ b := by
        unfold bkFlip
        split_ifs
        · exact le_of_lt hab
        · exact le_rfl
        · rw [hca]; exact le_of_lt hab
      rw [hbkd]
      exact lt_of_le_of_lt hbkc hTd_gt
    · by_cases hdb : T d = b
      · have hTc_lt : T c < a := by
          show (T c).1 < k
          have : (T d).1 = k + 1 := congrArg Fin.val hdb
          omega
        have hbkc : bkFlip a b T c = T c :=
          bkFlip_eq_self_of_not_pair T c (ne_of_lt hTc_lt) (ne_of_lt (lt_trans hTc_lt hab))
        have hbkd : a ≤ bkFlip a b T d := by
          unfold bkFlip
          split_ifs
          · exact le_rfl
          · exact le_of_lt hab
          · rw [hdb]; exact le_of_lt hab
        rw [hbkc]
        exact lt_of_lt_of_le hTc_lt hbkd
      · have hbkc : bkFlip a b T c ≤ T c := by
          unfold bkFlip
          split_ifs with hf hr
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hca h).elim
            · rw [h]; exact le_of_lt hab
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hca h).elim
            · rw [h]
          · exact le_rfl
        have hbkd : T d ≤ bkFlip a b T d := by
          unfold bkFlip
          split_ifs with hf hr
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]
            · exact (hdb h).elim
          · rcases hf with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact le_of_lt hab
            · exact (hdb h).elim
          · exact le_rfl
        exact lt_of_le_of_lt hbkc (lt_of_lt_of_le hTcd hbkd)

private lemma bkFlip_isSSYT {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) :
    IsSSYT p (bkFlip ⟨k, by omega⟩ ⟨k + 1, hk⟩ T) :=
  ⟨bkFlip_row_mono hk hT, bkFlip_col_strict hk hT⟩

private lemma bkFlip_isFrozenA_iff {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) (c : cells p) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    isFrozenA a b (bkFlip a b T) c ↔ isFrozenA a b T c := by
  intro a b
  have hab : a < b := by show k < k + 1; omega
  constructor
  · rintro ⟨h1, h2⟩
    rw [valAt_eq_some_iff] at h2
    obtain ⟨hc1, h2'⟩ := h2
    have hTc := (bkFlip_mem_pair_iff T c).mp (Or.inl h1)
    have hTc1 := (bkFlip_mem_pair_iff T ⟨(c.1.1 + 1, c.1.2), hc1⟩).mp (Or.inr h2')
    have hlt : T c < T ⟨(c.1.1 + 1, c.1.2), hc1⟩ :=
      hT.2 c ⟨(c.1.1 + 1, c.1.2), hc1⟩ rfl (Nat.lt_succ_self _)
    have hca : T c = a := by
      rcases hTc with h | h
      · exact h
      · exfalso
        rcases hTc1 with h' | h'
        · rw [h, h'] at hlt; exact not_lt_of_gt hab hlt
        · rw [h, h'] at hlt; exact lt_irrefl _ hlt
    have hc1b : T ⟨(c.1.1 + 1, c.1.2), hc1⟩ = b := by
      rcases hTc1 with h' | h'
      · exfalso; rw [hca, h'] at hlt; exact lt_irrefl _ hlt
      · exact h'
    exact ⟨hca, (valAt_eq_some_iff T _ _ _).mpr ⟨hc1, hc1b⟩⟩
  · intro hfrz
    obtain ⟨hca, h2⟩ := hfrz
    rw [valAt_eq_some_iff] at h2
    obtain ⟨hc1, hc1b⟩ := h2
    have hnfc : ¬ isFree a b T c := by
      rintro (⟨_, hnf⟩ | ⟨hcb, _⟩)
      · exact hnf ⟨hca, (valAt_eq_some_iff T _ _ _).mpr ⟨hc1, hc1b⟩⟩
      · exact (ne_of_lt hab) (hca.symm.trans hcb)
    have hnfc1 : ¬ isFree a b T ⟨(c.1.1 + 1, c.1.2), hc1⟩ := by
      have hfrz1 : isFrozenB a b T ⟨(c.1.1 + 1, c.1.2), hc1⟩ := by
        refine ⟨hc1b, Nat.succ_pos _, (valAt_eq_some_iff T _ _ _).mpr ?_⟩
        refine ⟨by simp [c.2], ?_⟩
        have : (⟨(c.1.1 + 1 - 1, c.1.2), by simp [c.2]⟩ : cells p) = c := by
          ext <;> simp
        rw [this, hca]
      rintro (⟨h1a, _⟩ | ⟨_, hnf⟩)
      · exact (ne_of_lt hab) (h1a.symm.trans hc1b)
      · exact hnf hfrz1
    refine ⟨by unfold bkFlip; rw [if_neg hnfc, hca], (valAt_eq_some_iff _ _ _ _).mpr ⟨hc1, ?_⟩⟩
    unfold bkFlip
    rw [if_neg hnfc1, hc1b]

private lemma bkFlip_isFrozenB_iff {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) (c : cells p) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    isFrozenB a b (bkFlip a b T) c ↔ isFrozenB a b T c := by
  intro a b
  have hab : a < b := by show k < k + 1; omega
  constructor
  · rintro ⟨h1, hpos, h2⟩
    rw [valAt_eq_some_iff] at h2
    obtain ⟨hc1, h2'⟩ := h2
    have hTc := (bkFlip_mem_pair_iff T c).mp (Or.inr h1)
    have hTc1 := (bkFlip_mem_pair_iff T ⟨(c.1.1 - 1, c.1.2), hc1⟩).mp (Or.inl h2')
    have hlt : T ⟨(c.1.1 - 1, c.1.2), hc1⟩ < T c :=
      hT.2 ⟨(c.1.1 - 1, c.1.2), hc1⟩ c rfl (by dsimp; omega)
    have hcb : T c = b := by
      rcases hTc with h | h
      · exfalso
        rcases hTc1 with h' | h'
        · rw [h, h'] at hlt; exact lt_irrefl _ hlt
        · rw [h, h'] at hlt; exact not_lt_of_gt hab hlt
      · exact h
    have hc1a : T ⟨(c.1.1 - 1, c.1.2), hc1⟩ = a := by
      rcases hTc1 with h' | h'
      · exact h'
      · exfalso; rw [hcb, h'] at hlt; exact lt_irrefl _ hlt
    exact ⟨hcb, hpos, (valAt_eq_some_iff T _ _ _).mpr ⟨hc1, hc1a⟩⟩
  · intro hfrz
    obtain ⟨hcb, hpos, h2⟩ := hfrz
    rw [valAt_eq_some_iff] at h2
    obtain ⟨hc1, hc1a⟩ := h2
    have hnfc : ¬ isFree a b T c := by
      rintro (⟨hca, _⟩ | ⟨_, hnf⟩)
      · exact (ne_of_lt hab) (hca.symm.trans hcb)
      · exact hnf ⟨hcb, hpos, (valAt_eq_some_iff T _ _ _).mpr ⟨hc1, hc1a⟩⟩
    have hnfc1 : ¬ isFree a b T ⟨(c.1.1 - 1, c.1.2), hc1⟩ := by
      have hfrz1 : isFrozenA a b T ⟨(c.1.1 - 1, c.1.2), hc1⟩ := by
        refine ⟨hc1a, (valAt_eq_some_iff T _ _ _).mpr ?_⟩
        have hmem : (c.1.1 - 1 + 1, c.1.2) ∈ cells p := by
          have : c.1.1 - 1 + 1 = c.1.1 := by omega
          rw [this]; exact c.2
        refine ⟨hmem, ?_⟩
        have : (⟨(c.1.1 - 1 + 1, c.1.2), hmem⟩ : cells p) = c := by
          ext
          · dsimp; omega
          · rfl
        rw [this, hcb]
      rintro (⟨_, hnf⟩ | ⟨h1b, _⟩)
      · exact hnf hfrz1
      · exact (ne_of_lt hab) (hc1a.symm.trans h1b)
    refine ⟨by unfold bkFlip; rw [if_neg hnfc, hcb], hpos, (valAt_eq_some_iff _ _ _ _).mpr ⟨hc1, ?_⟩⟩
    unfold bkFlip
    rw [if_neg hnfc1, hc1a]

private lemma bkFlip_isFree_iff {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) (c : cells p) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    isFree a b (bkFlip a b T) c ↔ isFree a b T c := by
  intro a b
  have hfrzA := bkFlip_isFrozenA_iff hk hT c
  have hfrzB := bkFlip_isFrozenB_iff hk hT c
  have hpair := bkFlip_mem_pair_iff (a := a) (b := b) T c
  have hab : a ≠ b := by
    intro h
    have hv : a.1 = b.1 := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  constructor
  · rintro (⟨h1, hnf⟩ | ⟨h1, hnf⟩)
    · rcases hpair.mp (Or.inl h1) with hTa | hTb
      · exact Or.inl ⟨hTa, fun hf => hnf (hfrzA.mpr hf)⟩
      · exact Or.inr ⟨hTb, fun hf => by
          have hb : bkFlip a b T c = b := (hfrzB.mpr hf).1
          exact hab (h1.symm.trans hb)⟩
    · rcases hpair.mp (Or.inr h1) with hTa | hTb
      · exact Or.inl ⟨hTa, fun hf => by
          have ha : bkFlip a b T c = a := (hfrzA.mpr hf).1
          exact hab (ha.symm.trans h1)⟩
      · exact Or.inr ⟨hTb, fun hf => hnf (hfrzB.mpr hf)⟩
  · rintro (⟨h1, hnf⟩ | ⟨h1, hnf⟩)
    · rcases hpair.mpr (Or.inl h1) with hFa | hFb
      · exact Or.inl ⟨hFa, fun hf => hnf (hfrzA.mp hf)⟩
      · exact Or.inr ⟨hFb, fun hf => by
          have hb : T c = b := (hfrzB.mp hf).1
          exact hab (h1.symm.trans hb)⟩
    · rcases hpair.mpr (Or.inr h1) with hFa | hFb
      · exact Or.inl ⟨hFa, fun hf => by
          have ha : T c = a := (hfrzA.mp hf).1
          exact hab (ha.symm.trans h1)⟩
      · exact Or.inr ⟨hFb, fun hf => hnf (hfrzB.mp hf)⟩

private lemma bkFlip_freeCols_eq {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) (i : ℕ) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    freeCols a b (bkFlip a b T) i = freeCols a b T i := by
  intro a b
  ext j
  simp only [freeCols, Finset.mem_filter]
  constructor
  · rintro ⟨hj, h, hf⟩
    exact ⟨hj, h, (bkFlip_isFree_iff hk hT ⟨(i, j), h⟩).mp hf⟩
  · rintro ⟨hj, h, hf⟩
    exact ⟨hj, h, (bkFlip_isFree_iff hk hT ⟨(i, j), h⟩).mpr hf⟩

private lemma bkFlip_freeACols_card {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) (i : ℕ) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    (freeACols a b (bkFlip a b T) i).card = (freeBCols a b T i).card := by
  intro a b
  have hab : a ≠ b := by
    intro h
    have hv : a.1 = b.1 := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have hEq : freeACols a b (bkFlip a b T) i =
      (freeCols a b T i).filter (fun j =>
        ((freeCols a b T i).filter (· < j)).card < (freeBCols a b T i).card) := by
    ext j
    rw [Finset.mem_filter]
    simp only [freeACols, freeCols, Finset.mem_filter]
    constructor
    · rintro ⟨hj, h, hfa⟩
      have hfree' : isFree a b (bkFlip a b T) ⟨(i, j), h⟩ := Or.inl hfa
      have hfree : isFree a b T ⟨(i, j), h⟩ := (bkFlip_isFree_iff hk hT _).mp hfree'
      refine ⟨⟨hj, h, hfree⟩, ?_⟩
      have hval := hfa.1
      rw [bkFlip_apply, if_pos hfree] at hval
      split_ifs at hval with hr
      · exact hr
      · exact (hab hval.symm).elim
    · rintro ⟨⟨hj, h, hfree⟩, hr⟩
      have hfree' : isFree a b (bkFlip a b T) ⟨(i, j), h⟩ := (bkFlip_isFree_iff hk hT _).mpr hfree
      have hval : bkFlip a b T ⟨(i, j), h⟩ = a := by
        rw [bkFlip_apply, if_pos hfree]
        exact if_pos hr
      refine ⟨hj, h, hval, ?_⟩
      rcases hfree' with ⟨_, hnf⟩ | ⟨hFb, _⟩
      · exact hnf
      · exact (hab (hval.symm.trans hFb)).elim
  rw [hEq]
  apply card_filter_rank_lt
  rw [freeCols_eq_union, Finset.card_union_of_disjoint (disjoint_freeACols_freeBCols hab T i)]
  exact Nat.le_add_left _ _

private lemma bkFlip_freeBCols_card {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) (i : ℕ) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    (freeBCols a b (bkFlip a b T) i).card = (freeACols a b T i).card := by
  intro a b
  have hab : a ≠ b := by
    intro h
    have hv : a.1 = b.1 := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have h1 : freeCols a b (bkFlip a b T) i = freeCols a b T i := bkFlip_freeCols_eq hk hT i
  have h2 : (freeCols a b (bkFlip a b T) i).card = (freeCols a b T i).card :=
    congrArg Finset.card h1
  have h3 : (freeACols a b (bkFlip a b T) i).card = (freeBCols a b T i).card :=
    bkFlip_freeACols_card hk hT i
  have h4 : (freeCols a b (bkFlip a b T) i).card =
      (freeACols a b (bkFlip a b T) i).card + (freeBCols a b (bkFlip a b T) i).card := by
    rw [freeCols_eq_union, Finset.card_union_of_disjoint (disjoint_freeACols_freeBCols hab _ i)]
  have h5 : (freeCols a b T i).card =
      (freeACols a b T i).card + (freeBCols a b T i).card := by
    rw [freeCols_eq_union, Finset.card_union_of_disjoint (disjoint_freeACols_freeBCols hab _ i)]
  omega

private lemma bkFlip_involutive {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {T : cells p → Fin n} (hT : IsSSYT p T) :
    let a : Fin n := ⟨k, by omega⟩
    let b : Fin n := ⟨k + 1, hk⟩
    bkFlip a b (bkFlip a b T) = T := by
  intro a b
  have hab : a < b := by show k < k + 1; omega
  funext c
  by_cases hfc : isFree a b T c
  · have hfc' : isFree a b (bkFlip a b T) c := (bkFlip_isFree_iff hk hT c).mpr hfc
    rw [bkFlip_apply a b (bkFlip a b T) c, if_pos hfc', bkFlip_freeCols_eq hk hT c.1.1,
      bkFlip_freeBCols_card hk hT c.1.1]
    have hlt_ab : ∀ j₁ ∈ freeACols a b T c.1.1, ∀ j₂ ∈ freeBCols a b T c.1.1, j₁ < j₂ := by
      intro j₁ hj₁ j₂ hj₂
      simp only [freeACols, freeBCols, Finset.mem_filter] at hj₁ hj₂
      obtain ⟨_, h1, hTa, _⟩ := hj₁
      obtain ⟨_, h2, hTb, _⟩ := hj₂
      by_contra hle
      have hle' : j₂ ≤ j₁ := Nat.le_of_not_lt hle
      have hmono := hT.1 ⟨(c.1.1, j₂), h2⟩ ⟨(c.1.1, j₁), h1⟩ rfl hle'
      rw [hTb, hTa] at hmono
      exact not_lt_of_ge hmono hab
    rcases hfc with hfa | hfb
    · have hc_mem : c.1.2 ∈ freeACols a b T c.1.1 := by
        simp only [freeACols, Finset.mem_filter, Finset.mem_range]
        exact ⟨cells_snd_lt c, c.2, hfa⟩
      have hsub : (freeCols a b T c.1.1).filter (· < c.1.2) ⊆
          (freeACols a b T c.1.1).erase c.1.2 := by
        intro j hj
        rw [Finset.mem_filter, freeCols_eq_union, Finset.mem_union] at hj
        rw [Finset.mem_erase]
        refine ⟨ne_of_lt hj.2, ?_⟩
        rcases hj.1 with hA | hB
        · exact hA
        · exact (lt_asymm hj.2 (hlt_ab c.1.2 hc_mem j hB)).elim
      have hcard : ((freeCols a b T c.1.1).filter (· < c.1.2)).card <
          (freeACols a b T c.1.1).card := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc_mem] at hle
        have hpos : 0 < (freeACols a b T c.1.1).card := Finset.card_pos.mpr ⟨c.1.2, hc_mem⟩
        omega
      rw [if_pos hcard, hfa.1]
    · have hc_mem : c.1.2 ∈ freeBCols a b T c.1.1 := by
        simp only [freeBCols, Finset.mem_filter, Finset.mem_range]
        exact ⟨cells_snd_lt c, c.2, hfb⟩
      have hsub : freeACols a b T c.1.1 ⊆ (freeCols a b T c.1.1).filter (· < c.1.2) := by
        intro j hj
        rw [Finset.mem_filter, freeCols_eq_union, Finset.mem_union]
        exact ⟨Or.inl hj, hlt_ab j hj c.1.2 hc_mem⟩
      have hcard : (freeACols a b T c.1.1).card ≤
          ((freeCols a b T c.1.1).filter (· < c.1.2)).card :=
        Finset.card_le_card hsub
      rw [if_neg (not_lt_of_ge hcard), hfb.1]
  · have hfc' : ¬ isFree a b (bkFlip a b T) c := mt (bkFlip_isFree_iff hk hT c).mp hfc
    rw [bkFlip_apply a b (bkFlip a b T) c, if_neg hfc', bkFlip_apply a b T c, if_neg hfc]

private lemma card_frozenA_eq_frozenB {n : ℕ} {p : Nat.Partition n} (a b : Fin n)
    (T : cells p → Fin n) :
    (Finset.univ.filter (fun c : cells p => isFrozenA a b T c)).card =
      (Finset.univ.filter (fun c : cells p => isFrozenB a b T c)).card := by
  refine Finset.card_bij
    (fun c hc => ⟨(c.1.1 + 1, c.1.2), by
      have h := (Finset.mem_filter.mp hc).2.2
      rw [valAt_eq_some_iff] at h
      exact h.1⟩) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    obtain ⟨hca, hbelow⟩ := hc.2
    rw [valAt_eq_some_iff] at hbelow
    obtain ⟨hc1, hTb⟩ := hbelow
    refine ⟨Finset.mem_univ _, hTb, Nat.succ_pos _, (valAt_eq_some_iff T _ _ _).mpr ?_⟩
    refine ⟨by simp [c.2], ?_⟩
    have : (⟨(c.1.1 + 1 - 1, c.1.2), by simp [c.2]⟩ : cells p) = c := by ext <;> simp
    rw [this, hca]
  · intro c₁ _ c₂ _ h
    have h1 := congrArg (fun x : cells p => x.1.1) h
    have h2 := congrArg (fun x : cells p => x.1.2) h
    dsimp at h1 h2
    ext
    · omega
    · exact h2
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdb, hpos, habove⟩ := hd.2
    rw [valAt_eq_some_iff] at habove
    obtain ⟨hd1, hTa⟩ := habove
    refine ⟨⟨(d.1.1 - 1, d.1.2), hd1⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hTa, (valAt_eq_some_iff T _ _ _).mpr ?_⟩
      have hmem : (d.1.1 - 1 + 1, d.1.2) ∈ cells p := by
        have : d.1.1 - 1 + 1 = d.1.1 := by omega
        rw [this]; exact d.2
      refine ⟨hmem, ?_⟩
      have : (⟨(d.1.1 - 1 + 1, d.1.2), hmem⟩ : cells p) = d := by
        ext
        · dsimp; omega
        · rfl
      rw [this, hdb]
    · ext
      · dsimp; omega
      · rfl

private lemma card_freeA_eq_sum {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n) :
    (Finset.univ.filter (fun c : cells p => isFreeA a b T c)).card =
      ∑ i ∈ Finset.range n, (freeACols a b T i).card := by
  have hsum : ∑ i ∈ Finset.range n, (freeACols a b T i).card =
      ∑ i ∈ Finset.range n, ((freeACols a b T i).image (fun j => (i, j))).card := by
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.card_image_of_injective _ (fun j₁ j₂ h => congrArg Prod.snd h)).symm
  rw [hsum, ← Finset.card_biUnion]
  · refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_biUnion]
      refine ⟨c.1.1, Finset.mem_range.mpr (cells_fst_lt c), ?_⟩
      rw [Finset.mem_image]
      refine ⟨c.1.2, ?_, rfl⟩
      simp only [freeACols, Finset.mem_filter, Finset.mem_range]
      exact ⟨cells_snd_lt c, c.2, hc.2⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, _, hx⟩ := hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [freeACols, Finset.mem_filter] at hj
      obtain ⟨_, hmem, hfa⟩ := hj
      exact ⟨⟨(i, j), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩, rfl⟩
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨j₁, _, rfl⟩ := hx1
    obtain ⟨j₂, _, hEq⟩ := hx2
    exact hne (congrArg Prod.fst hEq).symm

private lemma card_freeB_eq_sum {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n) :
    (Finset.univ.filter (fun c : cells p => isFreeB a b T c)).card =
      ∑ i ∈ Finset.range n, (freeBCols a b T i).card := by
  have hsum : ∑ i ∈ Finset.range n, (freeBCols a b T i).card =
      ∑ i ∈ Finset.range n, ((freeBCols a b T i).image (fun j => (i, j))).card := by
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.card_image_of_injective _ (fun j₁ j₂ h => congrArg Prod.snd h)).symm
  rw [hsum, ← Finset.card_biUnion]
  · refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_biUnion]
      refine ⟨c.1.1, Finset.mem_range.mpr (cells_fst_lt c), ?_⟩
      rw [Finset.mem_image]
      refine ⟨c.1.2, ?_, rfl⟩
      simp only [freeBCols, Finset.mem_filter, Finset.mem_range]
      exact ⟨cells_snd_lt c, c.2, hc.2⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨i, _, hx⟩ := hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [freeBCols, Finset.mem_filter] at hj
      obtain ⟨_, hmem, hfb⟩ := hj
      exact ⟨⟨(i, j), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩, rfl⟩
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨j₁, _, rfl⟩ := hx1
    obtain ⟨j₂, _, hEq⟩ := hx2
    exact hne (congrArg Prod.fst hEq).symm

private lemma card_eq_a_split {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n) :
    (Finset.univ.filter (fun c : cells p => T c = a)).card =
      (Finset.univ.filter (fun c : cells p => isFrozenA a b T c)).card +
      (Finset.univ.filter (fun c : cells p => isFreeA a b T c)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold isFreeA
    constructor
    · intro h
      by_cases hf : isFrozenA a b T c
      · exact Or.inl hf
      · exact Or.inr ⟨h, hf⟩
    · rintro (hf | ⟨h, _⟩)
      · exact hf.1
      · exact h
  · rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_filter] at hc1 hc2
    exact hc2.2.2 hc1.2

private lemma card_eq_b_split {n : ℕ} {p : Nat.Partition n} (a b : Fin n) (T : cells p → Fin n) :
    (Finset.univ.filter (fun c : cells p => T c = b)).card =
      (Finset.univ.filter (fun c : cells p => isFrozenB a b T c)).card +
      (Finset.univ.filter (fun c : cells p => isFreeB a b T c)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold isFreeB
    constructor
    · intro h
      by_cases hf : isFrozenB a b T c
      · exact Or.inl hf
      · exact Or.inr ⟨h, hf⟩
    · rintro (hf | ⟨h, _⟩)
      · exact hf.1
      · exact h
  · rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_filter] at hc1 hc2
    exact hc2.2.2 hc1.2

private lemma bkFlip_hasWeight {n : ℕ} {p : Nat.Partition n} {k : ℕ} (hk : k + 1 < n)
    {w : ℕ → ℕ} {T : cells p → Fin n} (hT : IsSSYT p T) (hw : HasWeight p w T) :
    HasWeight p (swapWeight w k (k + 1)) (bkFlip ⟨k, by omega⟩ ⟨k + 1, hk⟩ T) := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  intro x
  by_cases hxa : x = a
  · subst hxa
    have hsw : swapWeight w k (k + 1) a.1 = w b.1 := by
      simp [swapWeight, a, b]
    rw [hsw, ← hw b]
    rw [card_eq_a_split a b (bkFlip a b T), card_eq_b_split a b T]
    have hfrz : (Finset.univ.filter (fun c : cells p => isFrozenA a b (bkFlip a b T) c)).card =
        (Finset.univ.filter (fun c : cells p => isFrozenB a b T c)).card := by
      calc
        _ = (Finset.univ.filter (fun c : cells p => isFrozenA a b T c)).card := by
              congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact bkFlip_isFrozenA_iff hk hT c
        _ = (Finset.univ.filter (fun c : cells p => isFrozenB a b T c)).card :=
              card_frozenA_eq_frozenB a b T
    have hfree : (Finset.univ.filter (fun c : cells p => isFreeA a b (bkFlip a b T) c)).card =
        (Finset.univ.filter (fun c : cells p => isFreeB a b T c)).card := by
      rw [card_freeA_eq_sum, card_freeB_eq_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact bkFlip_freeACols_card hk hT i
    rw [hfrz, hfree]
  · by_cases hxb : x = b
    · subst hxb
      have hsw : swapWeight w k (k + 1) b.1 = w a.1 := by
        simp [swapWeight, a, b]
      rw [hsw, ← hw a]
      rw [card_eq_b_split a b (bkFlip a b T), card_eq_a_split a b T]
      have hfrz : (Finset.univ.filter (fun c : cells p => isFrozenB a b (bkFlip a b T) c)).card =
          (Finset.univ.filter (fun c : cells p => isFrozenA a b T c)).card := by
        calc
          _ = (Finset.univ.filter (fun c : cells p => isFrozenB a b T c)).card := by
                congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact bkFlip_isFrozenB_iff hk hT c
          _ = (Finset.univ.filter (fun c : cells p => isFrozenA a b T c)).card :=
                (card_frozenA_eq_frozenB a b T).symm
      have hfree : (Finset.univ.filter (fun c : cells p => isFreeB a b (bkFlip a b T) c)).card =
          (Finset.univ.filter (fun c : cells p => isFreeA a b T c)).card := by
        rw [card_freeB_eq_sum, card_freeA_eq_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact bkFlip_freeBCols_card hk hT i
      rw [hfrz, hfree]
    · have hne1 : x.1 ≠ k := fun h => hxa (Fin.ext h)
      have hne2 : x.1 ≠ k + 1 := fun h => hxb (Fin.ext h)
      have hsw : swapWeight w k (k + 1) x.1 = w x.1 := by
        simp [swapWeight, hne1, hne2]
      rw [hsw, ← hw x]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hTa : T c = a
        · exfalso
          rcases (bkFlip_mem_pair_iff (a := a) (b := b) T c).mpr (Or.inl hTa) with h1 | h1
          · exact hxa (h.symm.trans h1)
          · exact hxb (h.symm.trans h1)
        · by_cases hTb : T c = b
          · exfalso
            rcases (bkFlip_mem_pair_iff (a := a) (b := b) T c).mpr (Or.inr hTb) with h1 | h1
            · exact hxa (h.symm.trans h1)
            · exact hxb (h.symm.trans h1)
          · rwa [bkFlip_eq_self_of_not_pair T c hTa hTb] at h
      · intro h
        rw [bkFlip_eq_self_of_not_pair T c (by rwa [h]) (by rwa [h]), h]

private lemma kostka_swap_adj {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) (k : ℕ) (hk : k + 1 < n) :
    kostka p (swapWeight w k (k + 1)) = kostka p w := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, hk⟩
  unfold kostka
  refine Finset.card_bij (fun T _ => bkFlip a b T) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    obtain ⟨h1, h2, h3⟩ := hT.2
    have hss : IsSSYT p T := ⟨h1, h2⟩
    have hss' := bkFlip_isSSYT hk hss
    have hw' := bkFlip_hasWeight hk hss h3
    have hsw_inv : swapWeight (swapWeight w k (k + 1)) k (k + 1) = w := by
      funext i
      unfold swapWeight
      by_cases hi1 : i = k <;> by_cases hi2 : i = k + 1 <;> simp [hi1, hi2]
    rw [hsw_inv] at hw'
    exact ⟨Finset.mem_univ _, hss'.1, hss'.2, hw'⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_filter] at hT₁ hT₂
    have h1 := bkFlip_involutive hk ⟨hT₁.2.1, hT₁.2.2.1⟩
    have h2 := bkFlip_involutive hk ⟨hT₂.2.1, hT₂.2.2.1⟩
    rw [← h1, ← h2, heq]
  · intro T hT
    rw [Finset.mem_filter] at hT
    have hss : IsSSYT p T := ⟨hT.2.1, hT.2.2.1⟩
    have hss' := bkFlip_isSSYT hk hss
    have hw' := bkFlip_hasWeight hk hss hT.2.2.2
    refine ⟨bkFlip a b T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hss'.1, hss'.2, hw'⟩, ?_⟩
    exact bkFlip_involutive hk hss

private lemma kostka_swap_dist {n : ℕ} (p : Nat.Partition n) :
    ∀ d : ℕ, ∀ (w : ℕ → ℕ) (u : ℕ), u + d + 1 < n →
      kostka p (swapWeight w u (u + d + 1)) = kostka p w := by
  intro d
  induction d with
  | zero =>
    intro w u hu
    simpa using kostka_swap_adj p w u hu
  | succ d ih =>
    intro w u hu
    have hum : u ≠ u + d + 1 := by omega
    have huv : u ≠ u + (d + 1) + 1 := by omega
    have hmv : u + d + 1 ≠ u + (d + 1) + 1 := by omega
    have hmv_eq : u + (d + 1) + 1 = (u + d + 1) + 1 := by omega
    rw [← swapWeight_three w hum huv hmv, hmv_eq]
    rw [kostka_swap_adj p _ (u + d + 1) (by omega)]
    rw [ih _ u (by omega)]
    exact kostka_swap_adj p w (u + d + 1) (by omega)

end OMA.P_mo_506584_R1_H1

theorem OMA.solution : OMA.R_mo_506584_R1.H1 := by
  intro size shape weight first second hf hs
  change OMA.S_mo_506584.kostka shape (OMA.P_mo_506584_R1_H1.swapWeight weight first second) =
    OMA.S_mo_506584.kostka shape weight
  rcases lt_trichotomy first second with hlt | rfl | hgt
  · have hd : second = first + (second - first - 1) + 1 := by omega
    rw [hd]
    exact OMA.P_mo_506584_R1_H1.kostka_swap_dist shape (second - first - 1) weight first (by omega)
  · rw [OMA.P_mo_506584_R1_H1.swapWeight_self]
  · rw [OMA.P_mo_506584_R1_H1.swapWeight_comm]
    have hd : first = second + (first - second - 1) + 1 := by omega
    rw [hd]
    exact OMA.P_mo_506584_R1_H1.kostka_swap_dist shape (first - second - 1) weight second (by omega)
