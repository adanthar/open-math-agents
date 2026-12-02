import OMAReductions.R_Erdos583_erdos_583_R2

/-!
# Reduction Erdos583.erdos_583.R2.H1.R1

Step `H1` of reduction `Erdos583.erdos_583.R2` asks for the block invariant `PTree` on 2-connected
blocks with maximum degree at most 5. This file proves it from two special cases of a theorem of
Chu, Fan and Liu (Discrete Math. 344 (2021) 112212, Theorem 3.2).

Fix the root `y` and the demand `t`. Attach one pendant leaf at every vertex `v ≠ y` with `t v = 1`
and `B.degree v` even, and one at `y` when the number of vertices would otherwise be even. The new
graph has at most one vertex of degree 6 (namely `y`), so `H1` or `H2` decomposes it into at most
half as many paths as it has vertices. Restricting to the block keeps the count; a vertex of odd
degree is automatically an end, and a vertex with demand 2 and no end is made one by splitting a
path through it. When no leaf is attached and the block has 5 vertices (this includes `K₅` and
`K₅ − e`, the exceptions of `H1`), two leaves at the root are used instead.
-/

-- Reduction Erdos583.erdos_583.R2.H1.R1 of step Erdos583.erdos_583.R2.H1
-- Credit: @adanthar

namespace OMA.R_Erdos583_erdos_583_R2_H1_R1

open SimpleGraph

/-- Chu–Fan–Liu (Discrete Math. 344 (2021) 112212, Theorem 3.2) with no vertex of degree 6:
a connected graph with maximum degree at most 5, other than `K₃`, `K₅` and `K₅ − e`, decomposes into
at most `⌊n/2⌋` paths. (`K₃` is the connected graph with 3 vertices and 3 edges; `K₅` and `K₅ − e` are
the graphs with 5 vertices and at least 9 edges.) -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v ≤ 5) →
    ¬ (Fintype.card V = 3 ∧ G.edgeFinset.card = 3) →
    ¬ (Fintype.card V = 5 ∧ 9 ≤ G.edgeFinset.card) →
    ∃ L : List (V × V × G.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet ∧
      2 * L.length ≤ Fintype.card V

/-- Chu–Fan–Liu (Discrete Math. 344 (2021) 112212, Theorem 3.2) with exactly one vertex of degree 6:
a connected graph with one vertex of degree 6 and all other degrees at most 5 decomposes into at most
`⌊n/2⌋` paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∃ z, G.degree z = 6 ∧ ∀ v, v ≠ z → G.degree v ≤ 5) →
    ∃ L : List (V × V × G.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet ∧
      2 * L.length ≤ Fintype.card V

/-- Each path has two distinct ends. -/
theorem ends_sum {V : Type} [Fintype V] [DecidableEq V] {α : Type} (L : List (V × V × α))
    (hL : ∀ x ∈ L, x.1 ≠ x.2.1) :
    ∑ v, L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 2 * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : x.1 ≠ x.2.1 := hL x List.mem_cons_self
    have ih' := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons, ih']
    have h2 : (∑ v : V, if decide (x.1 = v ∨ x.2.1 = v) = true then 1 else 0) = 2 := by
      simp only [decide_eq_true_eq]
      rw [Finset.sum_boole]
      have : (Finset.univ.filter (fun v : V => x.1 = v ∨ x.2.1 = v)) = {x.1, x.2.1} := by
        ext v; simp [eq_comm]
      rw [this, Finset.card_pair hx]
      rfl
    omega

/-- A path meets its start vertex in at most one edge. -/
theorem path_start_count {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → p.edges.countP (fun e => decide (a ∈ e)) ≤ 1 := by
  intro a b p hp
  cases p with
  | nil => simp
  | @cons _ c _ h p' =>
    rw [Walk.cons_isPath_iff] at hp
    have h0 : p'.edges.countP (fun e => decide (a ∈ e)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he hae
      simp only [decide_eq_true_eq] at hae
      obtain ⟨z, rfl⟩ := (Sym2.mem_iff_exists.mp hae)
      exact hp.2 (Walk.fst_mem_support_of_mem_edges p' he)
    simp [Walk.edges_cons, h0]

/-- A path meets its end vertex in at most one edge. -/
theorem path_end_count {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : p.edges.countP (fun e => decide (b ∈ e)) ≤ 1 := by
  have := path_start_count p.reverse hp.reverse
  rwa [Walk.edges_reverse, List.countP_reverse] at this

/-- A vertex outside the support of a walk lies on none of its edges. -/
theorem count_zero_of_not_mem {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) (hv : v ∉ p.support) : p.edges.countP (fun e => decide (v ∈ e)) = 0 := by
  rw [List.countP_eq_zero]
  intro e he hve
  simp only [decide_eq_true_eq] at hve
  obtain ⟨z, rfl⟩ := (Sym2.mem_iff_exists.mp hve)
  exact hv (Walk.fst_mem_support_of_mem_edges p he)

/-- Splitting a finite set of edges along a pairwise disjoint cover. -/
theorem ncard_cover {β α : Type} [Finite β] (E : α → Set β) :
    ∀ (L : List α) (A : Set β), L.Pairwise (fun x y => Disjoint (E x) (E y)) →
      A ⊆ (⋃ x ∈ L, E x) → A.ncard = (L.map (fun x => (E x ∩ A).ncard)).sum := by
  intro L
  induction L with
  | nil => intro A _ hA; simp at hA; simp [hA]
  | cons x L ih =>
    intro A hP hA
    rw [List.pairwise_cons] at hP
    have hsplit : A = (E x ∩ A) ∪ (A \ E x) := by
      ext e; constructor
      · intro he; by_cases h : e ∈ E x
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨he, h⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (E x ∩ A) (A \ E x) := by
      rw [Set.disjoint_left]; intro e h1 h2; exact h2.2 h1.1
    have hsub : A \ E x ⊆ ⋃ y ∈ L, E y := by
      intro e ⟨he, hne⟩
      have := hA he
      simp only [List.mem_cons, Set.mem_iUnion] at this
      obtain ⟨y, hy, hey⟩ := this
      rcases hy with rfl | hy
      · exact absurd hey hne
      · exact Set.mem_biUnion hy hey
    have hrest := ih (A \ E x) hP.2 hsub
    have hcongr : (L.map (fun y => (E y ∩ (A \ E x)).ncard)) = (L.map (fun y => (E y ∩ A).ncard)) := by
      apply List.map_congr_left
      intro y hy
      congr 1
      ext e; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun h3 => ?_⟩
        exact Set.disjoint_left.mp (hP.1 y hy) h3 h1
    conv_lhs => rw [hsplit]
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hrest, hcongr]
    simp

/-- The edges of a path at a vertex, counted as a set. -/
theorem ncard_path_inc {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (v : V) :
    (p.toSubgraph.edgeSet ∩ G.incidenceSet v).ncard = p.edges.countP (fun e => decide (v ∈ e)) := by
  have hset : p.toSubgraph.edgeSet ∩ G.incidenceSet v =
      ((p.edges.filter (fun e => decide (v ∈ e))).toFinset : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_inter_iff, Walk.mem_edges_toSubgraph, List.coe_toFinset, List.mem_filter,
      decide_eq_true_eq, SimpleGraph.incidenceSet]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, p.edges_subset_edgeSet h1, h3⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.countP_eq_length_filter]
  exact (hp.isTrail.edges_nodup).filter _

/-- Degree of a vertex as a sum over a path decomposition. -/
theorem degree_eq_sum {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : List (V × V × G.Subgraph))
    (hL2 : L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet))
    (hL3 : (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet) (v : V) :
    G.degree v = (L.map (fun x => (x.2.2.edgeSet ∩ G.incidenceSet v).ncard)).sum := by
  rw [← card_incidenceSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  apply ncard_cover (fun x : V × V × G.Subgraph => x.2.2.edgeSet) L _ hL2
  rw [hL3]; exact G.incidenceSet_subset v

/-- If no path ends at `v`, the degree of `v` is even. -/
theorem even_degree_of_no_end {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (L : List (V × V × G.Subgraph))
    (hL1 : ∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2)
    (hL2 : L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet))
    (hL3 : (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet) (v : V)
    (he : L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0) : Even (G.degree v) := by
  rw [degree_eq_sum L hL2 hL3 v]
  rw [List.countP_eq_zero] at he
  have key : ∀ x ∈ L, Even ((x.2.2.edgeSet ∩ G.incidenceSet v).ncard) := by
    intro x hx
    obtain ⟨hne, p, hp, hpx⟩ := hL1 x hx
    have hnv := he x hx
    simp only [decide_eq_true_eq, not_or] at hnv
    rw [← hpx, ncard_path_inc p hp v, hp.isTrail.even_countP_edges_iff]
    intro _; exact ⟨fun h => hnv.1 h.symm, fun h => hnv.2 h.symm⟩
  clear he hL2 hL3 hL1
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (key x List.mem_cons_self).add (ih (fun y hy => key y (List.mem_cons_of_mem _ hy)))

/-- If fewer paths end at `v` than its degree, some path has `v` as an interior vertex. -/
theorem exists_interior {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (L : List (V × V × G.Subgraph))
    (hL1 : ∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2)
    (hL2 : L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet))
    (hL3 : (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet) (v : V)
    (hlt : L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) < G.degree v) :
    ∃ x ∈ L, ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2 ∧
      v ∈ p.support ∧ v ≠ x.1 ∧ v ≠ x.2.1 := by
  by_contra hcon
  push_neg at hcon
  rw [degree_eq_sum L hL2 hL3 v] at hlt
  have key : ∀ x ∈ L, (x.2.2.edgeSet ∩ G.incidenceSet v).ncard ≤
      if decide (x.1 = v ∨ x.2.1 = v) = true then 1 else 0 := by
    intro x hx
    obtain ⟨hne, p, hp, hpx⟩ := hL1 x hx
    rw [← hpx, ncard_path_inc p hp v]
    by_cases h1 : x.1 = v
    · have := path_start_count p hp
      rw [show (fun e : Sym2 V => decide (x.1 ∈ e)) = (fun e => decide (v ∈ e)) from by rw [h1]] at this
      simpa [h1] using this
    by_cases h2 : x.2.1 = v
    · have := path_end_count p hp
      rw [show (fun e : Sym2 V => decide (x.2.1 ∈ e)) = (fun e => decide (v ∈ e)) from by rw [h2]] at this
      simpa [h2] using this
    have hns : v ∉ p.support := fun hs =>
      h2 (hcon x hx p hp hpx hs (fun h => h1 h.symm)).symm
    rw [count_zero_of_not_mem p v hns]
    exact Nat.zero_le _
  clear hcon hL1 hL2 hL3
  induction L with
  | nil => simp at hlt
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons] at hlt
    have h1 := key x List.mem_cons_self
    have h2 := fun hlt' => ih hlt' (fun y hy => key y (List.mem_cons_of_mem _ hy))
    by_cases hc : List.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) L <
        (List.map (fun x => (x.2.2.edgeSet ∩ G.incidenceSet v).ncard) L).sum
    · exact h2 hc
    · omega

/-- Split one path of a decomposition at an interior vertex `v`. -/
theorem split_at {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (V × V × G.Subgraph))
    (hL1 : ∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2)
    (hL2 : L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet))
    (hL3 : (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet) (v : V)
    (x : V × V × G.Subgraph) (hx : x ∈ L) (p : G.Walk x.1 x.2.1) (hp : p.IsPath)
    (hpx : p.toSubgraph = x.2.2) (hv : v ∈ p.support) (hva : v ≠ x.1) (hvb : v ≠ x.2.1) :
    ∃ L' : List (V × V × G.Subgraph),
      (∀ x ∈ L', x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L'.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L', x.2.2.edgeSet) = G.edgeSet ∧ L'.length = L.length + 1 ∧
      ∀ w, L'.countP (fun z => decide (z.1 = w ∨ z.2.1 = w)) =
        L.countP (fun z => decide (z.1 = w ∨ z.2.1 = w)) + (if w = v then 2 else 0) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have hxne : x.1 ≠ x.2.1 := (hL1 x hx).1
  set q₁ := p.takeUntil v hv with hq₁
  set q₂ := p.dropUntil v hv with hq₂
  have hspec : p.edges = q₁.edges ++ q₂.edges := by
    rw [hq₁, hq₂, ← Walk.edges_append, Walk.take_spec]
  have hnd : (q₁.edges ++ q₂.edges).Nodup := hspec ▸ hp.isTrail.edges_nodup
  have hdis : Disjoint q₁.toSubgraph.edgeSet q₂.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]
    intro e h1 h2
    rw [Walk.mem_edges_toSubgraph] at h1 h2
    exact List.disjoint_of_nodup_append hnd h1 h2
  have hsub1 : q₁.toSubgraph.edgeSet ⊆ x.2.2.edgeSet := by
    intro e he; rw [Walk.mem_edges_toSubgraph] at he
    rw [← hpx, Walk.mem_edges_toSubgraph, hspec]; exact List.mem_append_left _ he
  have hsub2 : q₂.toSubgraph.edgeSet ⊆ x.2.2.edgeSet := by
    intro e he; rw [Walk.mem_edges_toSubgraph] at he
    rw [← hpx, Walk.mem_edges_toSubgraph, hspec]; exact List.mem_append_right _ he
  have hunion : ∀ e, e ∈ x.2.2.edgeSet ↔ e ∈ q₁.toSubgraph.edgeSet ∨ e ∈ q₂.toSubgraph.edgeSet := by
    intro e
    rw [← hpx, Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, hspec,
      List.mem_append]
  refine ⟨s ++ (x.1, v, q₁.toSubgraph) :: (v, x.2.1, q₂.toSubgraph) :: t, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | rfl | hz
    · exact hL1 z (List.mem_append_left _ hz)
    · exact ⟨fun h => hva h.symm, q₁, hp.takeUntil hv, rfl⟩
    · exact ⟨hvb, q₂, hp.dropUntil hv, rfl⟩
    · exact hL1 z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  · rw [List.pairwise_append] at hL2 ⊢
    obtain ⟨hs, hxt, hst⟩ := hL2
    rw [List.pairwise_cons] at hxt
    refine ⟨hs, ?_, ?_⟩
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hxt.2⟩
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hdis
        · exact (hxt.1 b hb).mono_left hsub1
      · intro b hb; exact (hxt.1 b hb).mono_left hsub2
    · intro a ha b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact (hst a ha x List.mem_cons_self).mono_right hsub1
      · exact (hst a ha x List.mem_cons_self).mono_right hsub2
      · exact hst a ha b (List.mem_cons_of_mem _ hb)
  · rw [← hL3]
    ext e
    simp only [Set.mem_iUnion, List.mem_append, List.mem_cons, exists_prop]
    constructor
    · rintro ⟨z, hz, he⟩
      rcases hz with hz | rfl | rfl | hz
      · exact ⟨z, Or.inl hz, he⟩
      · exact ⟨x, Or.inr (Or.inl rfl), hsub1 he⟩
      · exact ⟨x, Or.inr (Or.inl rfl), hsub2 he⟩
      · exact ⟨z, Or.inr (Or.inr hz), he⟩
    · rintro ⟨z, hz, he⟩
      rcases hz with hz | rfl | hz
      · exact ⟨z, Or.inl hz, he⟩
      · rcases (hunion e).1 he with h | h
        · exact ⟨_, Or.inr (Or.inl rfl), h⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨z, Or.inr (Or.inr (Or.inr hz)), he⟩
  · simp; omega
  · intro w
    simp only [List.countP_append, List.countP_cons]
    by_cases hw : w = v
    · subst hw
      simp [Ne.symm hva, Ne.symm hvb, hva, hvb]
      omega
    · by_cases h1 : x.1 = w
      · have h2 : x.2.1 ≠ w := fun h => hxne (h1.trans h.symm)
        simp [h1, h2, hw, Ne.symm hw]
      · simp [h1, hw, Ne.symm hw]

/-- Split at every vertex of `T` (each with no path ending there and degree at least 2). -/
theorem split_many {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : Finset V) : ∀ (L : List (V × V × G.Subgraph)),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) →
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) →
      (⋃ x ∈ L, x.2.2.edgeSet) = G.edgeSet →
      (∀ v ∈ T, L.countP (fun z => decide (z.1 = v ∨ z.2.1 = v)) = 0 ∧ 2 ≤ G.degree v) →
      ∃ L' : List (V × V × G.Subgraph),
        (∀ x ∈ L', x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L'.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L', x.2.2.edgeSet) = G.edgeSet ∧
        ∀ w, L'.countP (fun z => decide (z.1 = w ∨ z.2.1 = w)) =
          L.countP (fun z => decide (z.1 = w ∨ z.2.1 = w)) + (if w ∈ T then 2 else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    intro L h1 h2 h3 _
    exact ⟨L, h1, h2, h3, fun w => by simp⟩
  | @insert a T haT ih =>
    intro L h1 h2 h3 hT
    obtain ⟨L₂, h1', h2', h3', hc'⟩ := ih L h1 h2 h3 (fun v hv => hT v (Finset.mem_insert_of_mem hv))
    have ha := hT a (Finset.mem_insert_self a T)
    have hlt : L₂.countP (fun z => decide (z.1 = a ∨ z.2.1 = a)) < G.degree a := by
      rw [hc' a, ha.1]; simp [haT]; omega
    obtain ⟨x, hx, p, hp, hpx, hs, hxa, hxb⟩ := exists_interior L₂ h1' h2' h3' a hlt
    obtain ⟨L₃, g1, g2, g3, _, gc⟩ := split_at L₂ h1' h2' h3' a x hx p hp hpx hs hxa hxb
    refine ⟨L₃, g1, g2, g3, fun w => ?_⟩
    rw [gc w, hc' w]
    by_cases hw : w = a
    · subst hw; simp [haT]
    · simp [hw, Finset.mem_insert]

/-- A path of `B + leaves` between two block vertices stays in the block. -/
theorem pullback_core {V W : Type} {B : SimpleGraph V} {f : W → V} {G : SimpleGraph (V ⊕ W)}
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a)
    (hrr : ∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w')) :
    ∀ {x z : V ⊕ W} (p : G.Walk x z), p.IsPath → ∀ (u v : V), x = Sum.inl u → z = Sum.inl v →
      ∃ q : B.Walk u v, q.support.map Sum.inl = p.support ∧
        q.edges.map (Sym2.map Sum.inl) = p.edges := by
  intro x z p
  induction p with
  | nil =>
    intro _ u v hx hz
    subst hx
    obtain rfl : u = v := Sum.inl_injective hz
    exact ⟨Walk.nil, by simp, by simp⟩
  | @cons a b c h p' ih =>
    intro hp u v ha hc
    subst ha
    rw [Walk.cons_isPath_iff] at hp
    rcases b with b | w
    · obtain ⟨q', hs, he⟩ := ih hp.1 b v rfl hc
      refine ⟨Walk.cons ((hll u b).1 h) q', ?_, ?_⟩
      · simp [Walk.support_cons, hs]
      · simp [Walk.edges_cons, he]
    · exfalso
      have hfw : f w = u := (hlr u w).1 h
      clear ih
      cases p' with
      | nil => exact Sum.inr_ne_inl hc
      | @cons _ d _ h' p'' =>
        rcases d with d | w'
        · have hd : f w = d := (hlr d w).1 h'.symm
          apply hp.2
          rw [Walk.support_cons]
          apply List.mem_cons_of_mem
          rw [← hfw, hd]
          exact Walk.start_mem_support p''
        · exact hrr w w' h'

/-- Image edges are never leaf edges. -/
theorem not_leaf_of_map {V W : Type} (l : List (Sym2 V)) (v : V) (w : W) :
    s(Sum.inl v, Sum.inr w) ∉ l.map (Sym2.map Sum.inl) := by
  intro h
  rw [List.mem_map] at h
  obtain ⟨e, _, he⟩ := h
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inl_ne_inr h2
    · exact Sum.inl_ne_inr h1

/-- Counting at most two leaves. -/
theorem card_filter_le_two {W : Type} [Fintype W] [DecidableEq W] (P : W → Prop) [DecidablePred P]
    (w₀ w₁ : W) (c₀ c₁ : Prop) [Decidable c₀] [Decidable c₁]
    (h : ∀ w, P w → (w = w₀ ∧ c₀) ∨ (w = w₁ ∧ c₁)) :
    (Finset.univ.filter P).card ≤ (if c₀ then 1 else 0) + (if c₁ then 1 else 0) := by
  have hsub : Finset.univ.filter P ⊆ (if c₀ then {w₀} else ∅) ∪ (if c₁ then {w₁} else ∅) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases h w hw.2 with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · apply Finset.mem_union_left; simp [hc]
    · apply Finset.mem_union_right; simp [hc]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add <;> split_ifs <;> simp

/-- Classification of one path of `B + leaves` whose first vertex is a leaf. -/
theorem classify_inr {V W : Type} [Fintype W] [DecidableEq V] [DecidableEq W]
    {B : SimpleGraph V} {f : W → V} {G : SimpleGraph (V ⊕ W)}
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a)
    (hrr : ∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w'))
    (w₀ : W) {b : V ⊕ W} (p : G.Walk (Sum.inr w₀) b) (hp : p.IsPath) (hb : Sum.inr w₀ ≠ b) :
    (∃ a' b' : V, a' ≠ b' ∧ ∃ q : B.Walk a' b', q.IsPath ∧
        (∀ e, e ∈ q.edges ↔ Sym2.map Sum.inl e ∈ p.edges) ∧
        ∀ v, (Finset.univ.filter (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ p.edges)).card ≤
          (if a' = v then 1 else 0) + (if b' = v then 1 else 0)) ∨
    ((∀ e, Sym2.map Sum.inl e ∉ p.edges) ∧ ∃ v₀ : V, ∀ v,
        (Finset.univ.filter (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ p.edges)).card ≤
          if v = v₀ then 2 else 0) := by
  cases p with
  | nil => exact absurd rfl hb
  | @cons _ c _ h p₁ =>
    rw [Walk.cons_isPath_iff] at hp
    rcases c with d | w'
    swap
    · exact absurd h (hrr w₀ w')
    have hd : f w₀ = d := (hlr d w₀).1 h.symm
    have hmap_inj : ∀ e e' : Sym2 V, Sym2.map Sum.inl e = Sym2.map (Sum.inl : V → V ⊕ W) e' → e = e' :=
      fun e e' h => Sym2.map.injective Sum.inl_injective h
    have hfirst : ∀ e : Sym2 V, Sym2.map Sum.inl e ≠ s(Sum.inr w₀, (Sum.inl d : V ⊕ W)) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at he
        rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Sum.inl_ne_inr h1
        · exact Sum.inl_ne_inr h2
    have hleaf_first : ∀ (v : V) (w : W), s(Sum.inl v, Sum.inr w) = s(Sum.inr w₀, (Sum.inl d : V ⊕ W)) ↔
        w = w₀ ∧ v = d := by
      intro v w
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · exact absurd h1 Sum.inl_ne_inr
        · exact ⟨Sum.inr_injective h2, Sum.inl_injective h1⟩
      · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    rcases b with v₁ | w₁
    · -- the other end is a block vertex
      obtain ⟨q, hqs, hqe⟩ := pullback_core hll hlr hrr p₁ hp.1 d v₁ rfl rfl
      have hqp : q.IsPath := by
        rw [Walk.isPath_def]
        have := hp.1.support_nodup
        rw [← hqs] at this
        exact List.Nodup.of_map _ this
      have hedges : ∀ e, e ∈ (Walk.cons h p₁).edges ↔
          e = s(Sum.inr w₀, Sum.inl d) ∨ e ∈ q.edges.map (Sym2.map Sum.inl) := by
        intro e; rw [Walk.edges_cons, List.mem_cons, hqe]
      by_cases hdv : d = v₁
      · subst hdv
        have hqnil : q.edges = [] := by
          have := Walk.isPath_iff_eq_nil.1 hqp
          rw [this]; rfl
        right
        refine ⟨fun e he => ?_, d, fun v => ?_⟩
        · rcases (hedges _).1 he with h1 | h1
          · exact hfirst e h1
          · rw [hqnil] at h1; simp at h1
        · have := card_filter_le_two
            (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (Walk.cons h p₁).edges) w₀ w₀ (v = d) False
            (by
              intro w ⟨_, hw⟩
              rcases (hedges _).1 hw with h1 | h1
              · exact Or.inl ((hleaf_first v w).1 h1)
              · exact absurd h1 (not_leaf_of_map _ v w))
          refine this.trans ?_
          by_cases hv : v = d <;> simp [hv]
      · left
        refine ⟨d, v₁, hdv, q, hqp, fun e => ?_, fun v => ?_⟩
        · rw [hedges]
          constructor
          · intro he; exact Or.inr (List.mem_map_of_mem he)
          · rintro (h1 | h1)
            · exact absurd h1 (hfirst e)
            · rw [List.mem_map] at h1
              obtain ⟨e', he', hee⟩ := h1
              rwa [← hmap_inj _ _ hee]
        · have := card_filter_le_two
            (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (Walk.cons h p₁).edges) w₀ w₀ (d = v) False
            (by
              intro w ⟨_, hw⟩
              rcases (hedges _).1 hw with h1 | h1
              · have := (hleaf_first v w).1 h1
                exact Or.inl ⟨this.1, this.2.symm⟩
              · exact absurd h1 (not_leaf_of_map _ v w))
          refine this.trans ?_
          by_cases hv : d = v <;> simp [hv]
    · -- the other end is a leaf too
      have hp₁r : p₁.reverse.IsPath := hp.1.reverse
      generalize hr : p₁.reverse = r at hp₁r
      cases r with
      | @cons _ c' _ h' p₂ =>
        rw [Walk.cons_isPath_iff] at hp₁r
        rcases c' with d' | w''
        swap
        · exact absurd h' (hrr w₁ w'')
        have hd' : f w₁ = d' := (hlr d' w₁).1 h'.symm
        obtain ⟨q, hqs, hqe⟩ := pullback_core hll hlr hrr p₂ hp₁r.1 d' d rfl rfl
        have hqp : q.IsPath := by
          rw [Walk.isPath_def]
          have := hp₁r.1.support_nodup
          rw [← hqs] at this
          exact List.Nodup.of_map _ this
        have hp1e : ∀ e, e ∈ p₁.edges ↔ e ∈ p₁.reverse.edges := by
          intro e; rw [Walk.edges_reverse, List.mem_reverse]
        have hedges : ∀ e, e ∈ (Walk.cons h p₁).edges ↔
            e = s(Sum.inr w₀, Sum.inl d) ∨ e = s(Sum.inr w₁, Sum.inl d') ∨
              e ∈ q.edges.map (Sym2.map Sum.inl) := by
          intro e
          rw [Walk.edges_cons, List.mem_cons, hp1e, hr, Walk.edges_cons, List.mem_cons, hqe]
        have hsecond : ∀ e : Sym2 V, Sym2.map Sum.inl e ≠ s(Sum.inr w₁, (Sum.inl d' : V ⊕ W)) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Sum.inl_ne_inr h1
            · exact Sum.inl_ne_inr h2
        have hleaf_second : ∀ (v : V) (w : W),
            s(Sum.inl v, Sum.inr w) = s(Sum.inr w₁, (Sum.inl d' : V ⊕ W)) ↔ w = w₁ ∧ v = d' := by
          intro v w
          rw [Sym2.eq_iff]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
            · exact absurd h1 Sum.inl_ne_inr
            · exact ⟨Sum.inr_injective h2, Sum.inl_injective h1⟩
          · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
        by_cases hdd : d' = d
        · subst hdd
          have hqnil : q.edges = [] := by
            have := Walk.isPath_iff_eq_nil.1 hqp
            rw [this]; rfl
          right
          refine ⟨fun e he => ?_, d', fun v => ?_⟩
          · rcases (hedges _).1 he with h1 | h1 | h1
            · exact hfirst e h1
            · exact hsecond e h1
            · rw [hqnil] at h1; simp at h1
          · have := card_filter_le_two
              (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (Walk.cons h p₁).edges) w₀ w₁ (v = d') (v = d')
              (by
                intro w ⟨_, hw⟩
                rcases (hedges _).1 hw with h1 | h1 | h1
                · exact Or.inl ((hleaf_first v w).1 h1)
                · exact Or.inr ((hleaf_second v w).1 h1)
                · exact absurd h1 (not_leaf_of_map _ v w))
            refine this.trans ?_
            by_cases hv : v = d' <;> simp [hv]
        · left
          refine ⟨d', d, hdd, q, hqp, fun e => ?_, fun v => ?_⟩
          · rw [hedges]
            constructor
            · intro he; exact Or.inr (Or.inr (List.mem_map_of_mem he))
            · rintro (h1 | h1 | h1)
              · exact absurd h1 (hfirst e)
              · exact absurd h1 (hsecond e)
              · rw [List.mem_map] at h1
                obtain ⟨e', he', hee⟩ := h1
                rwa [← hmap_inj _ _ hee]
          · have := card_filter_le_two
              (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (Walk.cons h p₁).edges) w₁ w₀ (d' = v) (d = v)
              (by
                intro w ⟨_, hw⟩
                rcases (hedges _).1 hw with h1 | h1 | h1
                · have := (hleaf_first v w).1 h1
                  exact Or.inr ⟨this.1, this.2.symm⟩
                · have := (hleaf_second v w).1 h1
                  exact Or.inl ⟨this.1, this.2.symm⟩
                · exact absurd h1 (not_leaf_of_map _ v w))
            exact this

/-- Classification of one path of `B + leaves`. -/
theorem classify {V W : Type} [Fintype W] [DecidableEq V] [DecidableEq W]
    {B : SimpleGraph V} {f : W → V} {G : SimpleGraph (V ⊕ W)}
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a)
    (hrr : ∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w'))
    {a b : V ⊕ W} (hab : a ≠ b) (p : G.Walk a b) (hp : p.IsPath) :
    (∃ a' b' : V, a' ≠ b' ∧ ∃ q : B.Walk a' b', q.IsPath ∧
        (∀ e, e ∈ q.edges ↔ Sym2.map Sum.inl e ∈ p.edges) ∧
        ∀ v, (Finset.univ.filter (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ p.edges)).card ≤
          (if a' = v then 1 else 0) + (if b' = v then 1 else 0)) ∨
    ((∀ e, Sym2.map Sum.inl e ∉ p.edges) ∧ ∃ v₀ : V, ∀ v,
        (Finset.univ.filter (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ p.edges)).card ≤
          if v = v₀ then 2 else 0) := by
  rcases a with u | w₀
  · rcases b with v | w₁
    · obtain ⟨q, hqs, hqe⟩ := pullback_core hll hlr hrr p hp u v rfl rfl
      have hqp : q.IsPath := by
        rw [Walk.isPath_def]
        have := hp.support_nodup
        rw [← hqs] at this
        exact List.Nodup.of_map _ this
      left
      refine ⟨u, v, fun h => hab (h ▸ rfl), q, hqp, fun e => ?_, fun x => ?_⟩
      · rw [← hqe]
        constructor
        · intro he; exact List.mem_map_of_mem he
        · intro he
          rw [List.mem_map] at he
          obtain ⟨e', he', hee⟩ := he
          rwa [← Sym2.map.injective Sum.inl_injective hee]
      · have : Finset.univ.filter (fun w => f w = x ∧ s(Sum.inl x, Sum.inr w) ∈ p.edges) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro _ hw
          rw [← hqe] at hw
          exact not_leaf_of_map _ x w hw
        rw [this]; simp
    · have h := classify_inr hll hlr hrr w₁ p.reverse hp.reverse (fun h => Sum.inr_ne_inl h)
      simp only [Walk.edges_reverse, List.mem_reverse] at h
      exact h
  · exact classify_inr hll hlr hrr w₀ p hp hab

/-- Restriction of a list of edge-disjoint paths of `B + leaves` to the block. -/
theorem restrict_aux {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {B : SimpleGraph V} {f : W → V} {G : SimpleGraph (V ⊕ W)}
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a)
    (hrr : ∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w')) :
    ∀ (L₁ : List ((V ⊕ W) × (V ⊕ W) × G.Subgraph)),
      (∀ x ∈ L₁, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) →
      L₁.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) →
      ∃ L : List (V × V × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ q : B.Walk x.1 x.2.1, q.IsPath ∧ q.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (∀ e, e ∈ (⋃ x ∈ L, x.2.2.edgeSet) ↔ Sym2.map Sum.inl e ∈ (⋃ x ∈ L₁, x.2.2.edgeSet)) ∧
        ∃ π : V → ℕ, (∀ v, {w : W | f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (⋃ x ∈ L₁, x.2.2.edgeSet)}.ncard ≤
            L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) + 2 * π v) ∧
          L.length + ∑ v, π v ≤ L₁.length := by
  intro L₁
  induction L₁ with
  | nil =>
    intro _ _
    refine ⟨[], by simp, List.Pairwise.nil, by simp, fun _ => 0, fun v => by simp, by simp⟩
  | cons x L₁ ih =>
    intro hD1 hD2
    rw [List.pairwise_cons] at hD2
    obtain ⟨L, hL1, hL2, hL3, π, hπ, hlen⟩ :=
      ih (fun z hz => hD1 z (List.mem_cons_of_mem _ hz)) hD2.2
    obtain ⟨hxne, p, hp, hpx⟩ := hD1 x List.mem_cons_self
    have hxe : ∀ e, e ∈ x.2.2.edgeSet ↔ e ∈ p.edges := by
      intro e; rw [← hpx, Walk.mem_edges_toSubgraph]
    -- membership in the union over `x :: L₁`
    have hU : ∀ e, e ∈ (⋃ y ∈ x :: L₁, y.2.2.edgeSet) ↔ e ∈ p.edges ∨ e ∈ (⋃ y ∈ L₁, y.2.2.edgeSet) := by
      intro e
      simp only [Set.mem_iUnion, List.mem_cons, exists_prop]
      constructor
      · rintro ⟨y, hy, he⟩
        rcases hy with rfl | hy
        · exact Or.inl ((hxe e).1 he)
        · exact Or.inr ⟨y, hy, he⟩
      · rintro (he | ⟨y, hy, he⟩)
        · exact ⟨x, Or.inl rfl, (hxe e).2 he⟩
        · exact ⟨y, Or.inr hy, he⟩
    -- an edge of `x` is in no later path
    have hnot : ∀ e, e ∈ p.edges → e ∉ (⋃ y ∈ L₁, y.2.2.edgeSet) := by
      intro e he hU'
      simp only [Set.mem_iUnion, exists_prop] at hU'
      obtain ⟨y, hy, hey⟩ := hU'
      exact Set.disjoint_left.mp (hD2.1 y hy) ((hxe e).2 he) hey
    -- leaf-count splitting
    have hsplit : ∀ v, {w : W | f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (⋃ y ∈ x :: L₁, y.2.2.edgeSet)}.ncard ≤
        (Finset.univ.filter (fun w => f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ p.edges)).card +
        {w : W | f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ (⋃ y ∈ L₁, y.2.2.edgeSet)}.ncard := by
      intro v
      rw [← Set.ncard_coe_finset]
      refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_union_le _ _)
      intro w hw
      simp only [Set.mem_setOf_eq] at hw
      rcases (hU _).1 hw.2 with h | h
      · left; simp [hw.1, h]
      · right; exact ⟨hw.1, h⟩
    rcases classify hll hlr hrr hxne p hp with ⟨a', b', hab', q, hq, hqe, hcnt⟩ | ⟨hnoB, v₀, hcnt⟩
    · refine ⟨(a', b', q.toSubgraph) :: L, ?_, ?_, ?_, π, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨hab', q, hq, rfl⟩
        · exact hL1 z hz
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, hL2⟩
        rw [Set.disjoint_left]
        intro e he1 he2
        rw [Walk.mem_edges_toSubgraph, hqe] at he1
        have : e ∈ (⋃ z ∈ L, z.2.2.edgeSet) := Set.mem_biUnion hy he2
        exact hnot _ he1 ((hL3 e).1 this)
      · intro e
        rw [hU]
        constructor
        · intro he
          simp only [Set.mem_iUnion, List.mem_cons, exists_prop] at he
          obtain ⟨z, hz, he⟩ := he
          rcases hz with rfl | hz
          · rw [Walk.mem_edges_toSubgraph, hqe] at he; exact Or.inl he
          · exact Or.inr ((hL3 e).1 (Set.mem_biUnion hz he))
        · rintro (he | he)
          · exact Set.mem_biUnion List.mem_cons_self (by rw [Walk.mem_edges_toSubgraph, hqe]; exact he)
          · have := (hL3 e).2 he
            simp only [Set.mem_iUnion, exists_prop] at this
            obtain ⟨z, hz, hez⟩ := this
            exact Set.mem_biUnion (List.mem_cons_of_mem _ hz) hez
      · intro v
        refine (hsplit v).trans ?_
        have h1 := hcnt v
        have h2 := hπ v
        simp only [List.countP_cons]
        have hab2 : (if a' = v then 1 else 0) + (if b' = v then 1 else 0) =
            (if decide (a' = v ∨ b' = v) = true then 1 else 0) := by
          by_cases ha : a' = v
          · have hb : b' ≠ v := fun hb => hab' (ha.trans hb.symm)
            simp [ha, hb]
          · simp [ha]
        omega
      · simp only [List.length_cons]; omega
    · refine ⟨L, hL1, hL2, ?_, fun v => π v + (if v = v₀ then 1 else 0), ?_, ?_⟩
      · intro e
        rw [hL3 e, hU]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd h (hnoB e)
          · exact h
      · intro v
        refine (hsplit v).trans ?_
        have h1 := hcnt v
        have h2 := hπ v
        by_cases hv : v = v₀
        · subst hv; simp only [if_true] at h1 ⊢; omega
        · simp only [hv, if_false] at h1 ⊢; omega
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true, List.length_cons]
        omega

/-- Restriction of a decomposition of `B + leaves` to a decomposition of `B`. -/
theorem restrict {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {B : SimpleGraph V} {f : W → V} {G : SimpleGraph (V ⊕ W)}
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a)
    (hrr : ∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w'))
    (L₁ : List ((V ⊕ W) × (V ⊕ W) × G.Subgraph))
    (hD1 : ∀ x ∈ L₁, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2)
    (hD2 : L₁.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet))
    (hD3 : (⋃ x ∈ L₁, x.2.2.edgeSet) = G.edgeSet) :
    ∃ L : List (V × V × B.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ q : B.Walk x.1 x.2.1, q.IsPath ∧ q.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
      ∃ π : V → ℕ, (∀ v, (Finset.univ.filter (fun w => f w = v)).card ≤
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) + 2 * π v) ∧
        L.length + ∑ v, π v ≤ L₁.length := by
  obtain ⟨L, hL1, hL2, hL3, π, hπ, hlen⟩ := restrict_aux hll hlr hrr L₁ hD1 hD2
  refine ⟨L, hL1, hL2, ?_, π, fun v => ?_, hlen⟩
  · ext e
    rw [hL3 e, hD3]
    induction e using Sym2.ind with
    | _ a b => rw [Sym2.map_mk]; exact hll a b
  · have := hπ v
    rw [hD3] at this
    have hset : {w : W | f w = v ∧ s(Sum.inl v, Sum.inr w) ∈ G.edgeSet} =
        ((Finset.univ.filter (fun w => f w = v)) : Set W) := by
      ext w
      simp only [Set.mem_setOf_eq, SimpleGraph.mem_edgeSet, Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, (hlr v w).2 h⟩
    rw [hset, Set.ncard_coe_finset] at this
    exact this

/-- The block with pendant leaves attached by `f`. -/
theorem exists_leaf_graph {V W : Type} (B : SimpleGraph V) (f : W → V) :
    ∃ G : SimpleGraph (V ⊕ W), (∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b) ∧
      (∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a) ∧ (∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w')) := by
  refine ⟨SimpleGraph.fromRel (fun x y : V ⊕ W =>
    Sum.elim (fun a => Sum.elim (fun b => B.Adj a b) (fun w => f w = a) y) (fun _ => False) x), ?_, ?_, ?_⟩
  · intro a b
    simp only [SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq, Sum.elim_inl]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro h; exact ⟨h.ne, Or.inl h⟩
  · intro a w
    simp [SimpleGraph.fromRel_adj]
  · intro w w'
    simp [SimpleGraph.fromRel_adj]

theorem leaf_degree_inl {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {B : SimpleGraph V} [DecidableRel B.Adj] {f : W → V} {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a) (v : V) :
    G.degree (Sum.inl v) = B.degree v + (Finset.univ.filter (fun w => f w = v)).card := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have h : G.neighborFinset (Sum.inl v) = (B.neighborFinset v).map Function.Embedding.inl ∪
      (Finset.univ.filter (fun w => f w = v)).map Function.Embedding.inr := by
    ext x
    rcases x with a | w
    · simp [mem_neighborFinset, hll]
    · simp [mem_neighborFinset, hlr]
  rw [h, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h1 h2
  obtain ⟨a, _, rfl⟩ := h1
  obtain ⟨w, _, h⟩ := h2
  exact Sum.inr_ne_inl h

theorem leaf_degree_inr {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {f : W → V} {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj]
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a)
    (hrr : ∀ w w', ¬ G.Adj (Sum.inr w) (Sum.inr w')) (w : W) :
    G.degree (Sum.inr w) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have h : G.neighborFinset (Sum.inr w) = {Sum.inl (f w)} := by
    ext x
    rcases x with a | w'
    · simp only [mem_neighborFinset, Finset.mem_singleton, Sum.inl.injEq]
      rw [G.adj_comm, hlr]
      exact eq_comm
    · simp [mem_neighborFinset, hrr]
  rw [h, Finset.card_singleton]

theorem leaf_connected {V W : Type} {B : SimpleGraph V} {f : W → V} {G : SimpleGraph (V ⊕ W)}
    (hll : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) ↔ B.Adj a b)
    (hlr : ∀ a w, G.Adj (Sum.inl a) (Sum.inr w) ↔ f w = a) (hB : B.Connected) : G.Connected := by
  obtain ⟨v₀⟩ := hB.nonempty
  have hhom : ∀ a b, B.Reachable a b → G.Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b h
    let φ : B →g G := ⟨Sum.inl, fun h => (hll _ _).2 h⟩
    exact h.map φ
  have hall : ∀ x, G.Reachable (Sum.inl v₀) x := by
    intro x
    rcases x with a | w
    · exact hhom v₀ a (hB.preconnected v₀ a)
    · exact (hhom v₀ (f w) (hB.preconnected _ _)).trans (Adj.reachable ((hlr (f w) w).2 rfl))
  haveI : Nonempty (V ⊕ W) := ⟨Sum.inl v₀⟩
  exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

/-- A nontrivial walk starts with an edge. -/
theorem first_step {α : Type} {H : SimpleGraph α} {a b : α} (p : H.Walk a b) (hab : a ≠ b) :
    ∃ c, H.Adj a c := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, h⟩

/-- In a 2-connected block on at least 3 vertices every vertex has degree at least 2. -/
theorem two_le_degree {k : ℕ} (B : SimpleGraph (Fin k)) [DecidableRel B.Adj] (hk : 3 ≤ k)
    (hconn : B.Connected) (h2 : ∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) (v : Fin k) :
    2 ≤ B.degree v := by
  have hlt : ∀ s : Finset (Fin k), s.card ≤ 2 → ∃ w, w ∉ s := by
    intro s hs
    by_contra hcon
    push_neg at hcon
    have : (Finset.univ : Finset (Fin k)) ⊆ s := fun x _ => hcon x
    have := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨w, hw⟩ := hlt {v} (by simp)
  rw [Finset.mem_singleton] at hw
  obtain ⟨p⟩ := hconn.preconnected v w
  obtain ⟨u, hu⟩ := first_step p (Ne.symm hw)
  obtain ⟨w', hw'⟩ := hlt {v, u} Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
  obtain ⟨q⟩ := (h2 u).preconnected ⟨v, hu.ne⟩ ⟨w', hw'.2⟩
  have hvw : (⟨v, hu.ne⟩ : {x : Fin k | x ≠ u}) ≠ ⟨w', hw'.2⟩ := by
    intro h; apply hw'.1; exact (congrArg Subtype.val h).symm
  obtain ⟨c, hc⟩ := first_step q hvw
  have hadj : B.Adj v c.1 := by simpa using hc
  have hcu : c.1 ≠ u := c.2
  rw [← card_neighborFinset_eq_degree]
  calc 2 = ({u, c.1} : Finset (Fin k)).card := (Finset.card_pair (Ne.symm hcu)).symm
    _ ≤ _ := Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa [mem_neighborFinset] using hu
        · simpa [mem_neighborFinset] using hadj)


theorem pv_arith (E t : ℕ) (ht : t ≤ 2) (hE : E ≠ 0) :
    Int.natAbs ((E : ℤ) - (t : ℤ)) + (if t = 1 then 1 else 0) ≤ E := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with h | h | h <;> subst h <;> simp <;> omega

/-- From a decomposition of the block with the right budget, the PTree inequalities. -/
theorem finish {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
    (hδ : ∀ v, 2 ≤ B.degree v) (L : List (V × V × B.Subgraph))
    (hL1 : ∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2)
    (hL2 : L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet))
    (hL3 : (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet) (y : V) (t : V → ℕ) (ht : ∀ v, t v ≤ 2)
    (A d₁ : ℕ)
    (hA : (∑ v ∈ Finset.univ.erase y, L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))) +
      2 * ((Finset.univ.erase y).filter (fun v => t v = 1 ∧ Even (B.degree v) ∧
        L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0)).card = A)
    (hd : ((Finset.univ.erase y).filter (fun v => t v = 1)).card = d₁)
    (h1 : A + 1 ≤ Fintype.card V + d₁)
    (h2 : L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) + A ≤ Fintype.card V + 1 + d₁) :
    ∃ L' : List (V × V × B.Subgraph),
      (∀ x ∈ L', x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L'.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L', x.2.2.edgeSet) = B.edgeSet ∧
      (∑ v ∈ Finset.univ.erase y,
          Int.natAbs ((L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t v : ℤ))) + 1 ≤
        Fintype.card V ∧
      L'.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) +
        (∑ v ∈ Finset.univ.erase y,
          Int.natAbs ((L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t v : ℤ))) ≤
        Fintype.card V + 1 := by
  obtain ⟨L', g1, g2, g3, gc⟩ := split_many
    ((Finset.univ.erase y).filter (fun v => t v = 2 ∧ L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0))
    L hL1 hL2 hL3 (fun v hv => by
      rw [Finset.mem_filter] at hv
      exact ⟨hv.2.2, hδ v⟩)
  refine ⟨L', g1, g2, g3, ?_⟩
  have hpv : ∀ v ∈ Finset.univ.erase y,
      Int.natAbs ((L'.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t v : ℤ)) +
        (if t v = 1 then 1 else 0) ≤
      L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) +
        2 * (if (t v = 1 ∧ Even (B.degree v) ∧ L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0)
          then 1 else 0) := by
    intro v hv
    rw [gc v]
    have htv := ht v
    have h3 : t v = 0 ∨ t v = 1 ∨ t v = 2 := by omega
    by_cases h0 : L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0
    · have hev := even_degree_of_no_end L hL1 hL2 hL3 v h0
      have hc : (t v = 1 ∧ Even (B.degree v) ∧ L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0) ↔
          t v = 1 := ⟨fun h => h.1, fun h => ⟨h, hev, h0⟩⟩
      have hm : v ∈ (Finset.univ.erase y).filter (fun v => t v = 2 ∧
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0) ↔ t v = 2 := by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2.1, fun h => ⟨hv, h, h0⟩⟩
      simp only [hc, hm]
      rw [h0]
      rcases h3 with h3 | h3 | h3 <;> simp [h3]
    · have hc : ¬ (t v = 1 ∧ Even (B.degree v) ∧
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0) := fun h => h0 h.2.2
      have hm : v ∉ (Finset.univ.erase y).filter (fun v => t v = 2 ∧
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0) := by
        rw [Finset.mem_filter]
        exact fun h => h0 h.2.2
      rw [if_neg hc, if_neg hm]; simp only [Nat.add_zero, mul_zero]
      exact pv_arith _ _ htv h0
  have hsum := Finset.sum_le_sum hpv
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_boole] at hsum
  simp only [Nat.cast_id] at hsum
  have hy : L'.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) =
      L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) := by
    rw [gc y]; simp
  rw [hy]
  constructor <;> omega


/-- Blocks on five vertices: three paths with at least two ends at the root. -/
theorem osc_case (hH1 : H1) (hH2 : H2) {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    [DecidableRel B.Adj] (hcard : Fintype.card V = 5) (hconn : B.Connected)
    (hδ : ∀ v, 2 ≤ B.degree v) (y : V) :
    ∃ L : List (V × V × B.Subgraph),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧ L.length ≤ 3 ∧
      2 ≤ L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) := by
  obtain ⟨G, hll, hlr, hrr⟩ := exists_leaf_graph B (fun _ : Fin 2 => y)
  classical
  have hGc : G.Connected := leaf_connected hll hlr hconn
  have hcardG : Fintype.card (V ⊕ Fin 2) = 7 := by simp [Fintype.card_sum, hcard]
  have hdeg_inr : ∀ w, G.degree (Sum.inr w) = 1 := leaf_degree_inr hlr hrr
  have hdeg_inl : ∀ v, G.degree (Sum.inl v) =
      B.degree v + (Finset.univ.filter (fun _ : Fin 2 => y = v)).card := leaf_degree_inl hll hlr
  have hfy : (Finset.univ.filter (fun _ : Fin 2 => y = y)).card = 2 := by simp
  have hfv : ∀ v, v ≠ y → (Finset.univ.filter (fun _ : Fin 2 => y = v)).card = 0 := by
    intro v hv; simp [Ne.symm hv]
  have hBlt : ∀ v, B.degree v ≤ 4 := fun v => by have := B.degree_lt_card_verts v; omega
  obtain ⟨L₁, hD1, hD2, hD3, hlen⟩ : ∃ L₁ : List ((V ⊕ Fin 2) × (V ⊕ Fin 2) × G.Subgraph),
      (∀ x ∈ L₁, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
      L₁.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
      (⋃ x ∈ L₁, x.2.2.edgeSet) = G.edgeSet ∧ 2 * L₁.length ≤ Fintype.card (V ⊕ Fin 2) := by
    by_cases hy4 : B.degree y = 4
    · refine hH2 (V ⊕ Fin 2) G hGc ⟨Sum.inl y, by rw [hdeg_inl, hfy, hy4], fun x hx => ?_⟩
      rcases x with v | w
      · have hv : v ≠ y := fun h => hx (h ▸ rfl)
        rw [hdeg_inl, hfv v hv]; have := hBlt v; omega
      · rw [hdeg_inr]; omega
    · refine hH1 (V ⊕ Fin 2) G hGc (fun x => ?_) (fun h => ?_) (fun h => ?_)
      · rcases x with v | w
        · rw [hdeg_inl]
          by_cases hv : v = y
          · subst hv; rw [hfy]; have := hBlt v; omega
          · rw [hfv v hv]; have := hBlt v; omega
        · rw [hdeg_inr]; omega
      · rw [hcardG] at h; omega
      · rw [hcardG] at h; omega
  rw [hcardG] at hlen
  obtain ⟨L, hL1, hL2, hL3, π, hπ, hLlen⟩ := restrict hll hlr hrr L₁ hD1 hD2 hD3
  have hπy := hπ y
  rw [hfy] at hπy
  have hsingle : π y ≤ ∑ v, π v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
  by_cases he : 2 ≤ L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y))
  · exact ⟨L, hL1, hL2, hL3, by omega, he⟩
  · have hlt : L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) < B.degree y := by
      have := hδ y; omega
    obtain ⟨x, hx, p, hp, hpx, hs, hxa, hxb⟩ := exists_interior L hL1 hL2 hL3 y hlt
    obtain ⟨L', g1, g2, g3, glen, gc⟩ := split_at L hL1 hL2 hL3 y x hx p hp hpx hs hxa hxb
    refine ⟨L', g1, g2, g3, by omega, ?_⟩
    rw [gc y]; simp

theorem filter_val_card {k : ℕ} (D : Finset (Fin k)) (v : Fin k) :
    (Finset.univ.filter (fun w : {x // x ∈ D} => w.1 = v)).card = if v ∈ D then 1 else 0 := by
  split_ifs with hv
  · rw [Finset.card_eq_one]
    refine ⟨⟨v, hv⟩, ?_⟩
    ext w
    simp [Subtype.ext_iff]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    exact hv (hw ▸ w.2)

theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R2.H1 := by
  intro hH1 hH2
  unfold OMA.R_Erdos583_erdos_583_R2.H1
  intro k B _ hk hconn h2c _ _ _ hΔ y t ht
  have hδ : ∀ v, 2 ≤ B.degree v := two_le_degree B (by omega) hconn h2c
  have hcardk : Fintype.card (Fin k) = k := Fintype.card_fin k
  -- the budget lemma, specialised
  have hfin : ∀ (L : List (Fin k × Fin k × B.Subgraph)),
      (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) →
      L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) →
      (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet →
      (∑ v ∈ Finset.univ.erase y, L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))) +
        2 * ((Finset.univ.erase y).filter (fun v => t v = 1 ∧ Even (B.degree v) ∧
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0)).card + 1 ≤
        k + ((Finset.univ.erase y).filter (fun v => t v = 1)).card →
      L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) +
        ((∑ v ∈ Finset.univ.erase y, L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))) +
        2 * ((Finset.univ.erase y).filter (fun v => t v = 1 ∧ Even (B.degree v) ∧
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0)).card) ≤
        k + 1 + ((Finset.univ.erase y).filter (fun v => t v = 1)).card →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1 := by
    intro L hL1 hL2 hL3 hb1 hb2
    obtain ⟨L', g1, g2, g3, gS1, gS2⟩ := finish hδ L hL1 hL2 hL3 y t ht _ _ rfl rfl
      (by rw [hcardk]; exact hb1) (by rw [hcardk]; omega)
    rw [hcardk] at gS1 gS2
    exact ⟨L', g1, g2, g3, gS1, gS2⟩
  -- end counts sum to twice the number of paths
  have hsum : ∀ (L : List (Fin k × Fin k × B.Subgraph)), (∀ x ∈ L, x.1 ≠ x.2.1) →
      L.countP (fun x => decide (x.1 = y ∨ x.2.1 = y)) +
        (∑ v ∈ Finset.univ.erase y, L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))) = 2 * L.length := by
    intro L hL
    have h := Finset.add_sum_erase Finset.univ
      (fun v => L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))) (Finset.mem_univ y)
    rw [h]
    exact ends_sum L hL
  set D1e : Finset (Fin k) := Finset.univ.filter (fun v => v ≠ y ∧ t v = 1 ∧ Even (B.degree v)) with hD1e
  have hyD1e : y ∉ D1e := by simp [hD1e]
  have hD1e_le : D1e.card ≤ ((Finset.univ.erase y).filter (fun v => t v = 1)).card := by
    apply Finset.card_le_card
    intro v hv
    simp only [hD1e, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv.1, hv.2.1]
  have hZsub : ∀ (L : List (Fin k × Fin k × B.Subgraph)),
      (Finset.univ.erase y).filter (fun v => t v = 1 ∧ Even (B.degree v) ∧
        L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0) ⊆ D1e := by
    intro L v hv
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
    simp [hD1e, hv.1, hv.2.1, hv.2.2.1]
  by_cases hpar : (k + D1e.card) % 2 = 0 ∨ D1e ≠ ∅
  · -- leaves are attached: D' = D1e plus `y` when the parity asks for it
    set D' : Finset (Fin k) := if (k + D1e.card) % 2 = 0 then insert y D1e else D1e with hD'
    have hD'card : D'.card = D1e.card + (if (k + D1e.card) % 2 = 0 then 1 else 0) := by
      by_cases h : (k + D1e.card) % 2 = 0
      · simp only [hD', h, if_true]; rw [Finset.card_insert_of_notMem hyD1e]
      · simp only [hD', h, if_false]; omega
    have hyD' : y ∈ D' ↔ (k + D1e.card) % 2 = 0 := by
      by_cases h : (k + D1e.card) % 2 = 0
      · simp [hD', h]
      · simp [hD', h, hyD1e]
    have hD'sub : ∀ v, v ∈ D' → v ≠ y → v ∈ D1e := by
      intro v hv hvy
      by_cases h : (k + D1e.card) % 2 = 0
      · simp only [hD', h, if_true, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact absurd rfl hvy
        · exact hv
      · simpa [hD', h] using hv
    have hD1eD' : D1e ⊆ D' := by
      intro v hv
      by_cases h : (k + D1e.card) % 2 = 0
      · simp [hD', h, hv]
      · simp [hD', h, hv]
    have hD'pos : 1 ≤ D'.card := by
      rcases hpar with h | h
      · rw [hD'card]; simp [h]
      · exact (Finset.card_le_card hD1eD').trans' (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))
    obtain ⟨G, hll, hlr, hrr⟩ := exists_leaf_graph B (fun w : {x // x ∈ D'} => w.1)
    classical
    have hGc : G.Connected := leaf_connected hll hlr hconn
    have hcardG : Fintype.card (Fin k ⊕ {x // x ∈ D'}) = k + D'.card := by
      simp [Fintype.card_sum]
    have hdeg_inr : ∀ w, G.degree (Sum.inr w) = 1 := leaf_degree_inr hlr hrr
    have hdeg_inl : ∀ v, G.degree (Sum.inl v) = B.degree v + (if v ∈ D' then 1 else 0) := by
      intro v; rw [leaf_degree_inl hll hlr v, filter_val_card]
    have hdeg_other : ∀ v, v ≠ y → G.degree (Sum.inl v) ≤ 5 := by
      intro v hvy
      rw [hdeg_inl]
      by_cases hv : v ∈ D'
      · have h1 := hD'sub v hv hvy
        simp only [hD1e, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        have h2 := h1.2.2
        rw [Nat.even_iff] at h2
        have h3 := hΔ v
        simp only [hv, if_true]
        omega
      · simp only [hv, if_false]; have := hΔ v; omega
    obtain ⟨L₁, hD1, hD2, hD3, hlen⟩ : ∃ L₁ : List ((Fin k ⊕ {x // x ∈ D'}) × (Fin k ⊕ {x // x ∈ D'}) × G.Subgraph),
        (∀ x ∈ L₁, x.1 ≠ x.2.1 ∧ ∃ p : G.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L₁.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L₁, x.2.2.edgeSet) = G.edgeSet ∧ 2 * L₁.length ≤ Fintype.card (Fin k ⊕ {x // x ∈ D'}) := by
      by_cases hy5 : y ∈ D' ∧ B.degree y = 5
      · refine hH2 _ G hGc ⟨Sum.inl y, by rw [hdeg_inl]; simp [hy5.1, hy5.2], fun x hx => ?_⟩
        rcases x with v | w
        · exact hdeg_other v (fun h => hx (h ▸ rfl))
        · rw [hdeg_inr]; omega
      · refine hH1 _ G hGc (fun x => ?_) (fun h => ?_) (fun h => ?_)
        · rcases x with v | w
          · by_cases hvy : v = y
            · subst hvy
              rw [hdeg_inl]
              have := hΔ v
              by_cases hv : v ∈ D'
              · have : B.degree v ≠ 5 := fun h5 => hy5 ⟨hv, h5⟩
                simp only [hv, if_true]; omega
              · simp only [hv, if_false]; omega
            · exact hdeg_other v hvy
          · rw [hdeg_inr]; omega
        · rw [hcardG] at h; omega
        · rw [hcardG] at h; omega
    rw [hcardG] at hlen
    obtain ⟨L, hL1, hL2, hL3, π, hπ, hLlen⟩ := restrict hll hlr hrr L₁ hD1 hD2 hD3
    have hπ' : ∀ v, (if v ∈ D' then 1 else 0) ≤
        L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) + 2 * π v := by
      intro v; have := hπ v; rwa [filter_val_card] at this
    have hE := hsum L (fun x hx => (hL1 x hx).1)
    have hZ : ((Finset.univ.erase y).filter (fun v => t v = 1 ∧ Even (B.degree v) ∧
        L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0)).card ≤ ∑ v ∈ Finset.univ.erase y, π v := by
      rw [Finset.card_eq_sum_ones]
      refine le_trans (Finset.sum_le_sum (fun v hv => ?_)) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hvD : v ∈ D' := hD1eD' (hZsub L hv)
      have h0 : L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0 := (Finset.mem_filter.1 hv).2.2.2
      have := hπ' v
      simp only [hvD, if_true, h0] at this
      omega
    have hπsplit : ∑ v, π v = π y + ∑ v ∈ Finset.univ.erase y, π v :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ y)).symm
    have hπy := hπ' y
    apply hfin L hL1 hL2 hL3
    · by_cases hy : (k + D1e.card) % 2 = 0
      · have hyin : y ∈ D' := hyD'.2 hy
        simp only [hyin, if_true] at hπy
        rw [hD'card] at hlen; simp only [hy, if_true] at hlen
        omega
      · rw [hD'card] at hlen; simp only [hy, if_false] at hlen
        omega
    · by_cases hy : (k + D1e.card) % 2 = 0
      · have hyin : y ∈ D' := hyD'.2 hy
        simp only [hyin, if_true] at hπy
        rw [hD'card] at hlen; simp only [hy, if_true] at hlen
        omega
      · rw [hD'card] at hlen; simp only [hy, if_false] at hlen
        omega
  · -- no leaves: k is odd and every vertex with demand 1 has odd degree
    push_neg at hpar
    obtain ⟨hkodd, hD1e0⟩ := hpar
    have hZ0 : ∀ (L : List (Fin k × Fin k × B.Subgraph)),
        ((Finset.univ.erase y).filter (fun v => t v = 1 ∧ Even (B.degree v) ∧
          L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) = 0)).card = 0 := by
      intro L
      have := hZsub L
      rw [hD1e0] at this
      rw [Finset.subset_empty.1 this, Finset.card_empty]
    rw [hD1e0, Finset.card_empty] at hkodd
    by_cases hk5 : k = 5
    · subst hk5
      obtain ⟨L, hL1, hL2, hL3, hlen, hey⟩ := osc_case hH1 hH2 hcardk hconn hδ y
      have hE := hsum L (fun x hx => (hL1 x hx).1)
      apply hfin L hL1 hL2 hL3 <;> rw [hZ0 L] <;> omega
    · obtain ⟨L, hL1, hL2, hL3, hlen⟩ := hH1 (Fin k) B hconn hΔ
        (fun h => by rw [hcardk] at h; omega) (fun h => by rw [hcardk] at h; omega)
      rw [hcardk] at hlen
      have hE := hsum L (fun x hx => (hL1 x hx).1)
      apply hfin L hL1 hL2 hL3 <;> rw [hZ0 L] <;> omega

end OMA.R_Erdos583_erdos_583_R2_H1_R1
