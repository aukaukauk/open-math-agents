import Mathlib

/-!
# Enumerating recursively grown, unlabeled multigraphs

Source: https://mathoverflow.net/q/247749 (student). The graph at level one
is one loop. Per Alexandersson enumerated levels one through five in
https://mathoverflow.net/a/247805. The earlier statement in PR #155938 by
@unbowedgod encoded the first four levels via canonical labelings.
-/
namespace OMA.S_mo_247749

abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Graph (n : ℕ) := Multiset (Sym2 (Vertex n))

def used {n : ℕ} (g : Graph n) : Finset (Vertex n) :=
  Finset.univ.filter fun u => ∃ v, s(u,v) ∈ g

/-- A subdivision inserts a new vertex z in the chosen edge and adds the edge from z to t. -/
def splitEdge {n : ℕ} (g : Graph n) (u v z t : Vertex n) : Graph n :=
  s(u,z) ::ₘ s(z,v) ::ₘ s(z,t) ::ₘ g.erase s(u,v)

/-- One permitted construction step. The extra edge at a subdivision can be a loop. -/
inductive Step {n : ℕ} (g : Graph n) : Graph n → Prop where
  | add (u v) (hu : u ∈ used g) (hv : v ∈ used g) : Step g (s(u,v) ::ₘ g)
  | split (u v z t) (he : s(u,v) ∈ g) (hz : z ∉ used g) (ht : t ∈ insert z (used g)) :
      Step g (splitEdge g u v z t)

/-- Reachability counts operations starting after the initial one-loop graph. -/
inductive Reach {n : ℕ} : ℕ → Graph n → Prop where
  | base : Reach 0 {s(0,0)}
  | next {k g h} (prev : Reach k g) (move : Step g h) : Reach (k+1) h

def children {n : ℕ} (g : Graph n) : Finset (Graph n) :=
  let V := used g
  let added := (V ×ˢ V).image fun p => s(p.1,p.2) ::ₘ g
  let subdivided := (V ×ˢ V).biUnion fun p =>
    if s(p.1,p.2) ∈ g then (Finset.univ \ V).biUnion fun z =>
      (insert z V).image fun t => splitEdge g p.1 p.2 z t else ∅
  added ∪ subdivided

def generated (n : ℕ) : ℕ → Finset (Graph n)
  | 0 => {{s(0,0)}}
  | k+1 => (generated n k).biUnion children

def rename {n : ℕ} (e : Equiv.Perm (Vertex n)) (g : Graph n) : Graph n :=
  g.map (Sym2.map e)

/-- A graph's orbit identifies all labelings, retaining edge multiplicities and loops. -/
def orbit {n : ℕ} (g : Graph n) : Finset (Graph n) :=
  letI : Fintype (Equiv.Perm (Vertex n)) := fintypePerm
  Finset.univ.image fun e : Equiv.Perm (Vertex n) => rename e g

/-- After k operations, k+1 labels suffice since an operation adds at most one vertex. -/
def classes (k : ℕ) := (generated k k).image orbit

/- Executable canonical-label enumeration by Per Alexandersson; Lean implementation
adapted from @unbowedgod's statement in PR #155938. Its lists use only the vertices
present in the graph. Sorting every relabeling and taking the minimum gives a single
representative for each class. -/
namespace Canonical
abbrev Edge := Nat × Nat
abbrev Graph := List Edge

def edge (u v : Nat) : Edge := (min u v, max u v)

def vertices (g : Graph) : List Nat :=
  (g.flatMap fun (u, v) => [u, v]).eraseDups

def edgeLE (a b : Edge) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance (a b : Edge) : Decidable (edgeLE a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

def canonical (g : Graph) : Graph :=
  letI : Ord Edge := ⟨fun a b =>
    match compare a.1 b.1 with
    | .eq => compare a.2 b.2
    | order => order⟩
  let labelings := (vertices g).permutations'.map fun ordering =>
    (g.map fun (u, v) => edge (ordering.idxOf u) (ordering.idxOf v)).insertionSort edgeLE
  (labelings.foldl (fun best h =>
    some (best.elim h fun b => if (compare h b).isLT then h else b)) none).getD []

def children (g : Graph) : List Graph :=
  let vs := vertices g
  let fresh := (vs.foldl max 0) + 1
  let added := vs.flatMap fun u => vs.map fun v => edge u v :: g
  let split := g.zipIdx.flatMap fun ((u, v), i) =>
    (fresh :: vs).map fun w =>
      edge u fresh :: edge v fresh :: edge w fresh :: g.eraseIdx i
  added ++ split

def graphs : Nat → List Graph
  | 0 => [[(0, 0)]]
  | k + 1 => ((graphs k).flatMap fun g => (children g).map canonical).eraseDups

end Canonical

theorem main :
    (∀ {n : ℕ} (g h : Graph n), orbit g = orbit h ↔ ∃ e, rename e g = h) ∧
    (∀ {n k : ℕ} {g : Graph n}, Reach k g → (used g).card ≤ k+1) ∧
    (∀ k (A : Finset (Graph k)), A ∈ classes k ↔ ∃ g, Reach k g ∧ orbit g = A) ∧
    (classes 0).card = 1 ∧ (classes 1).card = 3 ∧ (classes 2).card = 11 ∧
    ([0, 1, 2, 3].map fun k => (Canonical.graphs k).length) = [1, 3, 11, 61] := by
  sorry

end OMA.S_mo_247749
