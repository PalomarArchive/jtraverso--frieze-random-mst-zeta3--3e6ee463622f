/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Spec

/-!
# Edge sets of `K_n`, forests and the minimum spanning tree

* `gr H`: the graph on `Fin n` with edge set `H : Finset (KEdge n)`; `kedges G` is the inverse.
* `kappa H`: the number of connected components of `gr H`.
* `card_add_kappa_of_isAcyclic`: a forest with edge set `A` has `|A| + κ(A) = n`.
* `card_inter_add_kappa`: if `T₀` is a minimum weight spanning tree, then for every threshold `t`
  the edges of `T₀` of weight `≤ t` form a spanning forest of the graph of all edges of weight
  `≤ t` (the exchange argument behind Kruskal's algorithm).
-/

@[expose] public section

namespace FriezeZeta3

open SimpleGraph Finset

variable {n : ℕ}

/-! ### Reachability transfer -/

/-- Reachability transfers along a map sending adjacent vertices to reachable ones. -/
theorem reach_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : V → W)
    (h : ∀ a b, G.Adj a b → G'.Reachable (f a) (f b)) {a b : V} (hab : G.Reachable a b) :
    G'.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Reachability is monotone under "adjacent implies reachable". -/
theorem reach_of_adj {V : Type*} {G G' : SimpleGraph V}
    (h : ∀ a b, G.Adj a b → G'.Reachable a b) {a b : V} (hab : G.Reachable a b) :
    G'.Reachable a b :=
  reach_map id h hab

/-! ### Edge sets and graphs -/

/-- The graph on `Fin n` whose edge set is `H`. -/
def gr (H : Finset (KEdge n)) : SimpleGraph (Fin n) :=
  fromEdgeSet (Subtype.val '' (H : Set (KEdge n)))

theorem gr_adj {H : Finset (KEdge n)} {u v : Fin n} :
    (gr H).Adj u v ↔ ∃ e ∈ H, e.1 = s(u, v) := by
  constructor
  · intro h
    rw [gr, fromEdgeSet_adj] at h
    obtain ⟨⟨e, he, hev⟩, -⟩ := h
    exact ⟨e, by simpa using he, hev⟩
  · rintro ⟨e, he, hev⟩
    rw [gr, fromEdgeSet_adj]
    refine ⟨⟨e, by simpa using he, hev⟩, ?_⟩
    rintro rfl
    exact e.2 (by rw [hev]; exact Sym2.mk_isDiag_iff.2 rfl)

theorem mem_edgeSet_gr {H : Finset (KEdge n)} {e : KEdge n} :
    (e : Sym2 (Fin n)) ∈ (gr H).edgeSet ↔ e ∈ H := by
  rw [gr, edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨e', he', h⟩, -⟩
    rw [Subtype.ext h] at he'
    simpa using he'
  · intro he
    exact ⟨⟨e, by simpa using he, rfl⟩, e.2⟩

theorem gr_mono {A B : Finset (KEdge n)} (h : A ⊆ B) : gr A ≤ gr B := by
  intro u v huv
  rw [gr_adj] at huv ⊢
  obtain ⟨e, he, hev⟩ := huv
  exact ⟨e, h he, hev⟩

theorem gr_empty : gr (∅ : Finset (KEdge n)) = ⊥ := by
  ext u v
  simp [gr_adj]

open Classical in
/-- The edge set of a graph on `Fin n`, as a finite set of edges of `K_n`. -/
noncomputable def kedges (G : SimpleGraph (Fin n)) : Finset (KEdge n) :=
  Finset.univ.filter (fun e : KEdge n => (e : Sym2 (Fin n)) ∈ G.edgeSet)

theorem mem_kedges {G : SimpleGraph (Fin n)} {e : KEdge n} :
    e ∈ kedges G ↔ (e : Sym2 (Fin n)) ∈ G.edgeSet := by
  simp [kedges]

theorem gr_kedges (G : SimpleGraph (Fin n)) : gr (kedges G) = G := by
  ext u v
  rw [gr_adj]
  constructor
  · rintro ⟨e, he, hev⟩
    rw [mem_kedges, hev] at he
    exact he
  · intro h
    exact ⟨⟨s(u, v), by simpa using h.ne⟩, by rw [mem_kedges]; exact h, rfl⟩

theorem kedges_gr (H : Finset (KEdge n)) : kedges (gr H) = H := by
  ext e
  rw [mem_kedges, mem_edgeSet_gr]

theorem kedges_mono {G G' : SimpleGraph (Fin n)} (h : G ≤ G') : kedges G ⊆ kedges G' := by
  intro e he
  rw [mem_kedges] at he ⊢
  exact edgeSet_mono h he

theorem treeWeight_eq (w : KEdge n → ℝ) (T : SimpleGraph (Fin n)) :
    treeWeight w T = ∑ e ∈ kedges T, w e := rfl

theorem card_kedges (G : SimpleGraph (Fin n)) : (kedges G).card = G.edgeSet.ncard := by
  have h : G.edgeSet = Subtype.val '' ((kedges G : Finset (KEdge n)) : Set (KEdge n)) := by
    ext e
    constructor
    · intro he
      refine ⟨⟨e, ?_⟩, by rw [mem_coe, mem_kedges]; exact he, rfl⟩
      exact G.not_isDiag_of_mem_edgeSet he
    · rintro ⟨e', he', rfl⟩
      rw [mem_coe, mem_kedges] at he'
      exact he'
  rw [h, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-! ### Number of components -/

/-- The number of connected components of the graph with edge set `H`. -/
noncomputable def kappa (H : Finset (KEdge n)) : ℕ := Nat.card (gr H).ConnectedComponent

theorem kappa_anti {A B : Finset (KEdge n)} (h : A ⊆ B) : kappa B ≤ kappa A :=
  ConnectedComponent.card_le_card_of_le (gr_mono h)

theorem card_cc_bot {V : Type*} [Finite V] :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
  symm
  refine Nat.card_eq_of_bijective (fun v => (⊥ : SimpleGraph V).connectedComponentMk v) ⟨?_, ?_⟩
  · intro u v huv
    exact reachable_bot.1 (ConnectedComponent.exact huv)
  · intro c
    induction c using ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩

theorem kappa_empty : kappa (∅ : Finset (KEdge n)) = n := by
  rw [kappa, gr_empty, card_cc_bot, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_cc_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    Nat.card G.ConnectedComponent = 1 := by
  have : Nonempty V := hG.nonempty
  have : Subsingleton G.ConnectedComponent := by
    constructor
    intro c d
    induction c using ConnectedComponent.ind with
    | h u =>
      induction d using ConnectedComponent.ind with
      | h v => exact ConnectedComponent.sound (hG.preconnected u v)
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
  have : Unique G.ConnectedComponent := uniqueOfSubsingleton (Classical.arbitrary _)
  exact Nat.card_unique

/-- Adding an edge between two non-reachable vertices merges exactly two components. -/
theorem card_cc_sup_edge {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Reachable x y) :
    Nat.card G.ConnectedComponent = Nat.card (G ⊔ edge x y).ConnectedComponent + 1 := by
  classical
  have hxy : x ≠ y := fun h' => h (h' ▸ Reachable.refl _)
  set G' := G ⊔ edge x y with hG'
  have key : ∀ a b, G'.Reachable a b → G.Reachable a b ∨ (G.Reachable a x ∧ G.Reachable y b) ∨
      (G.Reachable a y ∧ G.Reachable x b) := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons a c b hadj _ ih =>
      rcases hadj with hG | he
      · have hac := hG.reachable
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hac.trans h1)
        · exact Or.inr (Or.inl ⟨hac.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hac.trans h1, h2⟩)
      · rw [edge_adj] at he
        rcases he with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · rcases ih with h1 | ⟨h1, -⟩ | ⟨-, h2⟩
          · exact Or.inr (Or.inl ⟨Reachable.refl _, h1⟩)
          · exact absurd h1.symm h
          · exact Or.inl h2
        · rcases ih with h1 | ⟨-, h2⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inr ⟨Reachable.refl _, h1⟩)
          · exact Or.inl h2
          · exact absurd h1 h
  have hle : G ≤ G' := le_sup_left
  let φ : G.ConnectedComponent → G'.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle)
  have hφ : ∀ v, φ (G.connectedComponentMk v) = G'.connectedComponentMk v := fun v => rfl
  have hxy' : G'.Reachable x y := by
    refine Adj.reachable ?_
    right
    rw [edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
  set cy := G.connectedComponentMk y
  let g : {c : G.ConnectedComponent // c ≠ cy} → G'.ConnectedComponent := fun c => φ c.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      induction c using ConnectedComponent.ind with
      | h a =>
        induction d using ConnectedComponent.ind with
        | h b =>
          simp only [g, hφ] at hcd
          rcases key a b (ConnectedComponent.exact hcd) with h1 | ⟨-, h2⟩ | ⟨h1, -⟩
          · exact Subtype.ext (ConnectedComponent.sound h1)
          · exact absurd (ConnectedComponent.sound h2).symm hd
          · exact absurd (ConnectedComponent.sound h1) hc
    · intro c'
      induction c' using ConnectedComponent.ind with
      | h a =>
        by_cases ha : G.connectedComponentMk a = cy
        · refine ⟨⟨G.connectedComponentMk x, fun hx => h (ConnectedComponent.exact hx)⟩, ?_⟩
          simp only [g, hφ]
          exact ConnectedComponent.sound (hxy'.trans
            ((ConnectedComponent.exact ha).symm.mono hle))
        · exact ⟨⟨_, ha⟩, rfl⟩
  have h1 : Nat.card G'.ConnectedComponent = Nat.card {c : G.ConnectedComponent // c ≠ cy} :=
    (Nat.card_eq_of_bijective g hg).symm
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.2 ⟨cy⟩
  omega

/-- A forest with edge set `A` on `n` vertices has `|A| + κ(A) = n`. -/
theorem card_add_kappa_of_isAcyclic (A : Finset (KEdge n)) (hA : (gr A).IsAcyclic) :
    A.card + kappa A = n := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [kappa_empty]
  | @insert e A heA ih =>
    obtain ⟨e, hediag⟩ := e
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := fun h => hediag (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
      have hgr : gr (insert ⟨s(x, y), hediag⟩ A) = gr A ⊔ edge x y := by
        ext u v
        rw [gr_adj, sup_adj, gr_adj, edge_adj]
        constructor
        · rintro ⟨e', he', hev⟩
          rw [mem_insert] at he'
          rcases he' with rfl | he'
          · right
            refine ⟨?_, ?_⟩
            · rcases Sym2.eq_iff.1 hev with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.symm, h2.symm⟩
              · exact Or.inr ⟨h2.symm, h1.symm⟩
            · rintro rfl
              have hev' : s(x, y) = s(u, u) := hev
              exact hediag (by rw [hev']; exact Sym2.mk_isDiag_iff.2 rfl)
          · exact Or.inl ⟨e', he', hev⟩
        · rintro (⟨e', he', hev⟩ | ⟨h1, -⟩)
          · exact ⟨e', mem_insert_of_mem he', hev⟩
          · refine ⟨⟨s(x, y), hediag⟩, mem_insert_self _ _, ?_⟩
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
      rw [hgr] at hA
      obtain ⟨hA', hreach⟩ := isAcyclic_sup_fromEdgeSet_iff.1 hA
      have hnr : ¬ (gr A).Reachable x y := by
        intro hr
        rcases hreach hr with h | h
        · exact hxy h
        · rw [gr_adj] at h
          obtain ⟨e', he', hev⟩ := h
          have : e' = ⟨s(x, y), hediag⟩ := Subtype.ext hev
          exact heA (this ▸ he')
      have hk := card_cc_sup_edge hnr
      have := ih hA'
      rw [card_insert_of_notMem heA, kappa, hgr]
      rw [kappa] at this
      omega

theorem kappa_eq_one_of_connected {A : Finset (KEdge n)} (h : (gr A).Connected) : kappa A = 1 :=
  card_cc_of_connected h

/-- A tree on `Fin n` has `n - 1` edges. -/
theorem card_kedges_of_isTree {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    (kedges T).card + 1 = n := by
  have h := card_add_kappa_of_isAcyclic (kedges T) (by rw [gr_kedges]; exact hT.isAcyclic)
  rw [kappa_eq_one_of_connected (by rw [gr_kedges]; exact hT.connected)] at h
  exact h

/-! ### The exchange argument -/

/-- The edges of weight at most `t`. -/
noncomputable def below (w : KEdge n → ℝ) (t : ℝ) : Finset (KEdge n) :=
  Finset.univ.filter (fun e => w e ≤ t)

theorem mem_below {w : KEdge n → ℝ} {t : ℝ} {e : KEdge n} : e ∈ below w t ↔ w e ≤ t := by
  simp [below]

/-- **Exchange lemma.** If `T₀` is a spanning tree of minimum weight, then for every threshold `t`
the edges of `T₀` of weight `≤ t` form a spanning forest of the graph of edges of weight `≤ t`:
their number is `n - κ(below w t)`. -/
theorem card_inter_add_kappa (w : KEdge n → ℝ) (T₀ : SimpleGraph (Fin n)) (hT₀ : T₀.IsTree)
    (hmin : ∀ T : SimpleGraph (Fin n), T.IsTree → treeWeight w T₀ ≤ treeWeight w T) (t : ℝ) :
    (kedges T₀ ∩ below w t).card + kappa (below w t) = n := by
  classical
  set T := kedges T₀ with hTdef
  set H := below w t with hHdef
  set A := T ∩ H with hAdef
  have hAT : A ⊆ T := inter_subset_left
  have hAH : A ⊆ H := inter_subset_right
  have hgrT : gr T = T₀ := gr_kedges T₀
  have hAac : (gr A).IsAcyclic := hT₀.isAcyclic.anti (hgrT ▸ gr_mono hAT)
  have hA := card_add_kappa_of_isAcyclic A hAac
  -- every edge of `H` joins vertices reachable in `A`
  have hall : ∀ x y, (gr H).Adj x y → (gr A).Reachable x y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, y, hHxy, hnr⟩ := hcon
    rw [gr_adj] at hHxy
    obtain ⟨e, heH, hexy⟩ := hHxy
    have hxy : x ≠ y := fun h => e.2 (by rw [hexy, h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have heA : e ∉ A := by
      intro heA
      exact hnr (Adj.reachable (gr_adj.2 ⟨e, heA, hexy⟩))
    have heT : e ∉ T := fun heT => heA (mem_inter.2 ⟨heT, heH⟩)
    -- the graph of `T ∪ {e}` is connected and contains the forest `A + e`
    set U := insert e T with hU
    have hUconn : (gr U).Connected :=
      hT₀.connected.mono (hgrT ▸ gr_mono (subset_insert _ _))
    have hG1 : (gr A ⊔ edge x y).IsAcyclic := hAac.sup_edge_of_not_reachable hnr
    have hG1le : gr A ⊔ edge x y ≤ gr U := by
      refine sup_le (gr_mono ((hAT).trans (subset_insert _ _))) ?_
      intro u v huv
      rw [edge_adj] at huv
      rw [gr_adj]
      refine ⟨e, mem_insert_self _ _, ?_⟩
      rcases huv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · exact hexy
      · rw [hexy]; exact Sym2.eq_swap
    obtain ⟨F, hF1, hFU, hF⟩ := hUconn.exists_isTree_le_of_le_of_isAcyclic hG1le hG1
    set T' := kedges F
    have hT'U : T' ⊆ U := by
      have := kedges_mono hFU
      rwa [kedges_gr] at this
    have heT' : e ∈ T' := by
      rw [mem_kedges, hexy]
      exact hF1 (Or.inr (by rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩))
    have hAT' : A ⊆ T' := by
      have := kedges_mono (le_sup_left.trans hF1)
      rwa [kedges_gr] at this
    have hcT : T.card + 1 = n := card_kedges_of_isTree hT₀
    have hcT' : T'.card + 1 = n := card_kedges_of_isTree hF
    have hcU : U.card = T.card + 1 := card_insert_of_notMem heT
    have hsd : (U \ T').card = 1 := by
      rw [card_sdiff_of_subset hT'U]
      omega
    obtain ⟨f, hf⟩ := card_eq_one.1 hsd
    have hfU : f ∈ U \ T' := by rw [hf]; exact mem_singleton_self f
    rw [mem_sdiff] at hfU
    have hfe : f ≠ e := fun h => hfU.2 (h ▸ heT')
    have hfT : f ∈ T := by
      rcases mem_insert.1 hfU.1 with h | h
      · exact absurd h hfe
      · exact h
    have hfH : f ∉ H := fun hfH => hfU.2 (hAT' (mem_inter.2 ⟨hfT, hfH⟩))
    rw [hHdef, mem_below, not_le] at hfH
    rw [hHdef, mem_below] at heH
    -- weights
    have hsum : ∑ g ∈ U, w g = ∑ g ∈ T', w g + w f := by
      rw [← sum_sdiff hT'U, hf, sum_singleton, add_comm]
    have hsumU : ∑ g ∈ U, w g = w e + ∑ g ∈ T, w g := sum_insert heT
    have := hmin F hF
    rw [treeWeight_eq, treeWeight_eq] at this
    linarith
  -- hence `κ(A) ≤ κ(H)`
  have hle : kappa A ≤ kappa H := by
    unfold kappa
    refine Nat.card_le_card_of_injective
      (ConnectedComponent.map (Hom.ofLE (gr_mono hAH))) ?_
    intro c d hcd
    induction c using ConnectedComponent.ind with
    | h a =>
      induction d using ConnectedComponent.ind with
      | h b =>
        have hab : (gr H).Reachable a b := ConnectedComponent.exact hcd
        exact ConnectedComponent.sound (reach_of_adj hall hab)
  have hge : kappa H ≤ kappa A := kappa_anti hAH
  omega

end FriezeZeta3
