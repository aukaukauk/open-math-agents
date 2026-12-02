import OMAStatements.S_mo_247749

open OMA.S_mo_247749

private theorem used_left {n} {g : Graph n} {u v} (h : s(u,v) ∈ g) : u ∈ used g :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h⟩

private theorem child_iff {n} (g h : Graph n) : h ∈ children g ↔ Step g h := by
  simp only [children, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_biUnion]
  constructor
  · rintro (⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩ | ⟨⟨u,v⟩, _, child⟩)
    · exact .add _ _ hu hv
    · by_cases he : s(u,v) ∈ g
      · simp only [he, ↓reduceIte, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_image] at child
        obtain ⟨z, hz, t, ht, rfl⟩ := child
        exact .split _ _ _ _ he hz ht
      · simp [he] at child
  · rintro (⟨u, v, hu, hv⟩ | ⟨u,v,z,t,he,hz,ht⟩)
    · exact Or.inl ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
    · right
      refine ⟨⟨u,v⟩, ⟨used_left he, used_left (v := u) (by rw [Sym2.eq_swap]; exact he)⟩, ?_⟩
      simp only [he, ↓reduceIte, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact ⟨z, hz, t, ht, rfl⟩

private theorem generated_iff {n} (k : ℕ) (h : Graph n) : h ∈ generated n k ↔ Reach k h := by
  induction k generalizing h with
  | zero =>
    simp only [generated, Finset.mem_singleton]
    exact ⟨fun eq => eq ▸ Reach.base, fun h => by cases h; rfl⟩
  | succ k ih =>
    simp only [generated, Finset.mem_biUnion, ih, child_iff]
    exact ⟨fun ⟨g,hg,hh⟩ => .next hg hh, fun hh => by cases hh with | next p s => exact ⟨_,p,s⟩⟩

private theorem rename_trans {n} (e f : Equiv.Perm (Vertex n)) (g : Graph n) :
    rename f (rename e g) = rename (e.trans f) g := by
  simp only [rename, Multiset.map_map, ← Sym2.map_comp]
  rfl

private theorem mem_orbit {n} (g h : Graph n) : h ∈ orbit g ↔ ∃ e, rename e g = h := by
  simp [orbit]

private theorem orbit_iff {n} (g h : Graph n) : orbit g = orbit h ↔ ∃ e, rename e g = h := by
  constructor
  · intro he
    apply (mem_orbit _ _).mp
    rw [he]
    apply (mem_orbit _ _).mpr
    exact ⟨Equiv.refl _, by simp [rename]⟩
  · rintro ⟨e,rfl⟩
    ext a
    simp only [mem_orbit]
    have cancel (f : Equiv.Perm (Vertex n)) : e.trans (e.symm.trans f) = f := by ext x; simp
    exact ⟨fun ⟨f,hf⟩ => ⟨e.symm.trans f, by simpa [rename_trans, cancel] using hf⟩,
           fun ⟨f,hf⟩ => ⟨e.trans f, by rwa [← rename_trans]⟩⟩

private theorem support_bound {n k : ℕ} {g : Graph n} (h : Reach k g) : (used g).card ≤ k+1 := by
  have ends {a b c d : Vertex n} (he : s(a,b) = s(c,d)) : a = c ∨ a = d :=
    (Sym2.eq_iff.mp he).imp And.left And.left
  induction h with
  | base =>
    have sub : used ({s(0,0)} : Graph n) ⊆ {0} := by
      intro x hx
      obtain ⟨_,v,hv⟩ := Finset.mem_filter.mp hx
      simp only [Multiset.mem_singleton, Sym2.eq_iff, or_self] at hv
      simpa using hv.1
    simpa using Finset.card_le_card sub
  | @next k g h prev step ih =>
    cases step with
    | add u v hu hv =>
      have sub : used (s(u,v) ::ₘ g) ⊆ used g := by
        intro a ha
        obtain ⟨_,b,hb⟩ := Finset.mem_filter.mp ha
        rcases Multiset.mem_cons.mp hb with eq | old
        · rcases ends eq with rfl | rfl <;> assumption
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, old⟩
      exact (Finset.card_le_card sub).trans (by omega)
    | split u v z t he hz ht =>
      have hu : u ∈ used g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, he⟩
      have hv : v ∈ used g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by rw [Sym2.eq_swap]; exact he⟩
      have sub : used (splitEdge g u v z t) ⊆ insert z (used g) := by
        intro a ha
        obtain ⟨_,b,hb⟩ := Finset.mem_filter.mp ha
        simp only [splitEdge, Multiset.mem_cons] at hb
        rcases hb with e | e | e | old
        · rcases ends e with rfl | rfl <;> simp [hu]
        · rcases ends e with rfl | rfl <;> simp [hv]
        · rcases ends e with rfl | rfl <;> simp [ht]
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, Multiset.mem_of_mem_erase old⟩)
      have bound := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem hz] at bound
      omega


private theorem finiteOne : (classes 0).card = 1 := by decide +kernel
private theorem finiteTwo : (classes 1).card = 3 := by decide +kernel
private theorem finiteThree : (classes 2).card = 11 := by decide +kernel
private theorem canonicalCounts : ([0, 1, 2, 3].map fun k => (Canonical.graphs k).length) =
    [1, 3, 11, 61] := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_247749.main := by
  refine ⟨orbit_iff, support_bound, ?_, finiteOne, finiteTwo, finiteThree, canonicalCounts⟩
  intro k A
  simp [classes, generated_iff]
