/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Graph
public import MatrixTreeLib.MatrixTree

/-!
# Components of a graph on `Fin n`, counted by vertex sets

* `IsComp H S`: `S` is the vertex set of a connected component of `gr H`;
  `kappa H = #{S | IsComp H S}`.
* For `S ⊆ Fin n` with `|S| = k`, edge sets `B` inside `S` are transported to graphs on `Fin k`
  (`pull S B`, inverse `push S`), so that Cayley's formula counts the spanning trees of `S`:
  `#(treesIn S) = k ^ (k - 2)` (`card_treesIn`, from the registered entry `matrix-tree`).
* `S` is a component whose edges form a tree iff `H ∩ dom S ∈ treesIn S`, where `dom S` is the
  set of edges meeting `S`; this event depends only on the edges in `dom S`.
* Pointwise inequalities between the number `compsCard H k` of components of size `k` and
  counts of edge configurations, used for the expectations in `FriezeZeta3.Prob`.
-/

@[expose] public section

namespace FriezeZeta3

open SimpleGraph Finset

variable {n : ℕ}

/-! ### Components as vertex sets -/

/-- `S` is the vertex set of a connected component of `gr H`. -/
def IsComp (H : Finset (KEdge n)) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v, (gr H).Reachable u v ↔ v ∈ S

open Classical in
/-- The vertex sets of the components of `gr H`. -/
noncomputable def comps (H : Finset (KEdge n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsComp H)

theorem mem_comps {H : Finset (KEdge n)} {S : Finset (Fin n)} : S ∈ comps H ↔ IsComp H S := by
  simp [comps]

open Classical in
theorem isComp_supp (H : Finset (KEdge n)) (c : (gr H).ConnectedComponent) :
    IsComp H (Finset.univ.filter (fun v => (gr H).connectedComponentMk v = c)) := by
  classical
  induction c using ConnectedComponent.ind with
  | h u =>
    refine ⟨⟨u, by simp⟩, fun u' hu' v => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hu' ⊢
    rw [← hu', ConnectedComponent.eq]
    exact ⟨Reachable.symm, Reachable.symm⟩

theorem kappa_eq_card_comps (H : Finset (KEdge n)) : kappa H = (comps H).card := by
  classical
  rw [kappa, ← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective
    (fun c => ⟨Finset.univ.filter (fun v => (gr H).connectedComponentMk v = c),
      mem_comps.2 (isComp_supp H c)⟩) ⟨?_, ?_⟩
  · intro c d hcd
    have h := congrArg Subtype.val hcd
    simp only at h
    induction c using ConnectedComponent.ind with
    | h u =>
      have : u ∈ Finset.univ.filter (fun v => (gr H).connectedComponentMk v = d) := by
        rw [← h]; simp
      simpa using this
  · rintro ⟨S, hS⟩
    rw [mem_comps] at hS
    obtain ⟨⟨u, hu⟩, hS⟩ := hS
    refine ⟨(gr H).connectedComponentMk u, Subtype.ext ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and]
    rw [eq_comm, ConnectedComponent.eq, hS u hu v]

theorem IsComp.eq_or_disjoint {H : Finset (KEdge n)} {S S' : Finset (Fin n)} (h : IsComp H S)
    (h' : IsComp H S') : S = S' ∨ Disjoint S S' := by
  by_cases hd : Disjoint S S'
  · exact Or.inr hd
  · left
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 hd
    ext x
    rw [← h.2 v hv x, h'.2 v hv' x]

/-- The number of components of `gr H` with exactly `k` vertices. -/
noncomputable def compsCard (H : Finset (KEdge n)) (k : ℕ) : ℕ :=
  ((comps H).filter (fun S => S.card = k)).card

theorem kappa_eq_sum_compsCard (H : Finset (KEdge n)) :
    kappa H = ∑ k ∈ range (n + 1), compsCard H k := by
  classical
  rw [kappa_eq_card_comps]
  refine card_eq_sum_card_fiberwise (fun S _ => mem_coe.2 (mem_range.2 ?_))
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  omega

theorem sum_card_comps_le (H : Finset (KEdge n)) : ∑ S ∈ comps H, S.card ≤ n := by
  classical
  have hdisj : ((comps H : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro S hS S' hS' hne
    rcases (mem_comps.1 hS).eq_or_disjoint (mem_comps.1 hS') with h | h
    · exact absurd h hne
    · exact h
  have h1 := card_biUnion hdisj
  simp only [id] at h1
  rw [← h1]
  have := card_le_univ ((comps H).biUnion id)
  rwa [Fintype.card_fin] at this

theorem sum_mul_compsCard_le (H : Finset (KEdge n)) :
    ∑ k ∈ range (n + 1), k * compsCard H k ≤ n := by
  classical
  refine le_trans (le_of_eq ?_) (sum_card_comps_le H)
  have hmaps : ∀ S ∈ comps H, S.card ∈ range (n + 1) := by
    intro S _
    rw [mem_range]
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  rw [compsCard, sum_const_nat (fun S hS => (mem_filter.1 hS).2), mul_comm]

theorem compsCard_zero (H : Finset (KEdge n)) : compsCard H 0 = 0 := by
  classical
  rw [compsCard, card_eq_zero, filter_eq_empty_iff]
  intro S hS h0
  exact (mem_comps.1 hS).1.ne_empty (card_eq_zero.1 h0)

/-- Components of size `> K` number at most `n / (K + 1)`. -/
theorem sum_compsCard_gt_le (H : Finset (KEdge n)) (K : ℕ) :
    (K + 1) * ∑ k ∈ (range (n + 1)).filter (fun k => K < k), compsCard H k ≤ n := by
  rw [mul_sum]
  refine le_trans ?_ (sum_mul_compsCard_le H)
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun k => k * compsCard H k)
    (filter_subset (fun k => K < k) (range (n + 1))))
  exact sum_le_sum fun k hk => Nat.mul_le_mul_right _ (mem_filter.1 hk).2

/-- At most one component has more than `n / 2` vertices, so `κ - 1 ≤ #{components of size
≤ n / 2}`. -/
theorem kappa_sub_one_le (H : Finset (KEdge n)) :
    kappa H - 1 ≤ ∑ k ∈ Icc 1 (n / 2), compsCard H k := by
  classical
  have hbig := sum_compsCard_gt_le H (n / 2)
  have hsplit := sum_filter_add_sum_filter_not (range (n + 1)) (fun k : ℕ => n / 2 < k)
    (fun k : ℕ => compsCard H k)
  have hsmall : ∑ k ∈ (range (n + 1)).filter (fun k => ¬ n / 2 < k), compsCard H k =
      ∑ k ∈ Icc 1 (n / 2), compsCard H k := by
    have : (range (n + 1)).filter (fun k => ¬ n / 2 < k) = insert 0 (Icc 1 (n / 2)) := by
      ext k
      simp only [mem_filter, mem_range, not_lt, mem_insert, mem_Icc]
      omega
    rw [this, sum_insert (by simp), compsCard_zero, zero_add]
  rw [kappa_eq_sum_compsCard, ← hsplit, hsmall]
  have : ∑ k ∈ (range (n + 1)).filter (fun k => n / 2 < k), compsCard H k ≤ 1 := by
    by_contra hc
    push Not at hc
    have : (n / 2 + 1) * 2 ≤ (n / 2 + 1) *
        ∑ k ∈ (range (n + 1)).filter (fun k => n / 2 < k), compsCard H k :=
      Nat.mul_le_mul_left _ hc
    omega
  omega

/-! ### Transport of a vertex set `S` to `Fin |S|` -/

/-- The increasing enumeration of `S`. -/
noncomputable def emb (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (S.orderEmbOfFin rfl).toEmbedding

theorem emb_mem (S : Finset (Fin n)) (i : Fin S.card) : emb S i ∈ S :=
  S.orderEmbOfFin_mem rfl i

theorem exists_emb_eq {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) : ∃ i, emb S i = v := by
  have : v ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact hv
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hi⟩

open Classical in
/-- The edges with both ends in `S`. -/
noncomputable def edgesIn (S : Finset (Fin n)) : Finset (KEdge n) :=
  Finset.univ.filter (fun e : KEdge n => ∀ v ∈ (e : Sym2 (Fin n)), v ∈ S)

open Classical in
/-- The edges with exactly one end in `S`. -/
noncomputable def cross (S : Finset (Fin n)) : Finset (KEdge n) :=
  Finset.univ.filter (fun e : KEdge n =>
    (∃ v ∈ (e : Sym2 (Fin n)), v ∈ S) ∧ ∃ v ∈ (e : Sym2 (Fin n)), v ∉ S)

/-- The edges meeting `S`. -/
noncomputable def dom (S : Finset (Fin n)) : Finset (KEdge n) := edgesIn S ∪ cross S

theorem mem_edgesIn {S : Finset (Fin n)} {e : KEdge n} :
    e ∈ edgesIn S ↔ ∀ v ∈ (e : Sym2 (Fin n)), v ∈ S := by
  simp [edgesIn]

theorem mem_cross {S : Finset (Fin n)} {e : KEdge n} :
    e ∈ cross S ↔ (∃ v ∈ (e : Sym2 (Fin n)), v ∈ S) ∧ ∃ v ∈ (e : Sym2 (Fin n)), v ∉ S := by
  simp [cross]

theorem disjoint_edgesIn_cross (S : Finset (Fin n)) : Disjoint (edgesIn S) (cross S) := by
  rw [Finset.disjoint_left]
  intro e he hc
  obtain ⟨-, v, hv, hvS⟩ := mem_cross.1 hc
  exact hvS (mem_edgesIn.1 he v hv)

theorem edgesIn_subset_dom (S : Finset (Fin n)) : edgesIn S ⊆ dom S := subset_union_left

theorem cross_subset_dom (S : Finset (Fin n)) : cross S ⊆ dom S := subset_union_right

/-- The graph on `Fin |S|` obtained by pulling back the edges `B` along `emb S`. -/
noncomputable def pull (S : Finset (Fin n)) (B : Finset (KEdge n)) : SimpleGraph (Fin S.card) :=
  (gr B).comap (emb S)

/-- The edge set in `K_n` of the image of a graph on `Fin |S|`. -/
noncomputable def push (S : Finset (Fin n)) (T : SimpleGraph (Fin S.card)) : Finset (KEdge n) :=
  kedges (T.map (emb S))

theorem pull_adj {S : Finset (Fin n)} {B : Finset (KEdge n)} {i j : Fin S.card} :
    (pull S B).Adj i j ↔ (gr B).Adj (emb S i) (emb S j) := by
  simp [pull]

theorem push_subset (S : Finset (Fin n)) (T : SimpleGraph (Fin S.card)) :
    push S T ⊆ edgesIn S := by
  intro e he
  rw [push, mem_kedges] at he
  rw [mem_edgesIn]
  obtain ⟨e, hediag⟩ := e
  induction e using Sym2.ind with
  | h u v =>
    have : (T.map (emb S)).Adj u v := he
    rw [map_adj] at this
    obtain ⟨u', v', -, rfl, rfl⟩ := this
    intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact emb_mem S u'
    · exact emb_mem S v'

theorem pull_push (S : Finset (Fin n)) (T : SimpleGraph (Fin S.card)) :
    pull S (push S T) = T := by
  rw [pull, push, gr_kedges, comap_map_eq]

theorem push_pull {S : Finset (Fin n)} {B : Finset (KEdge n)} (hB : B ⊆ edgesIn S) :
    push S (pull S B) = B := by
  rw [push, pull]
  have : ((gr B).comap (emb S)).map (emb S) = gr B := by
    refine le_antisymm (map_comap_le _ _) ?_
    intro u v huv
    rw [map_adj]
    obtain ⟨e, he, hev⟩ := gr_adj.1 huv
    have hS := mem_edgesIn.1 (hB he)
    obtain ⟨i, rfl⟩ := exists_emb_eq (hS u (by rw [hev]; exact Sym2.mem_mk_left u v))
    obtain ⟨j, rfl⟩ := exists_emb_eq (hS v (by rw [hev]; exact Sym2.mem_mk_right _ v))
    exact ⟨i, j, by rw [comap_adj]; exact huv, rfl, rfl⟩
  rw [this, kedges_gr]

theorem card_push (S : Finset (Fin n)) (T : SimpleGraph (Fin S.card)) :
    (push S T).card = T.edgeSet.ncard := by
  rw [push, card_kedges, edgeSet_map,
    Set.ncard_image_of_injective _ (emb S).sym2Map.injective]

theorem card_eq_ncard_pull {S : Finset (Fin n)} {B : Finset (KEdge n)} (hB : B ⊆ edgesIn S) :
    B.card = (pull S B).edgeSet.ncard := by
  conv_lhs => rw [← push_pull hB]
  rw [card_push]

theorem reach_pull {S : Finset (Fin n)} {B : Finset (KEdge n)} {i j : Fin S.card}
    (h : (pull S B).Reachable i j) : (gr B).Reachable (emb S i) (emb S j) :=
  reach_map (emb S) (fun a b hab => (pull_adj.1 hab).reachable) h

theorem reach_lift {S : Finset (Fin n)} {B : Finset (KEdge n)} (hB : B ⊆ edgesIn S)
    {i : Fin S.card} {v : Fin n} (h : (gr B).Reachable (emb S i) v) :
    ∃ j, emb S j = v ∧ (pull S B).Reachable i j := by
  obtain ⟨p⟩ := h
  generalize hu : emb S i = u at p
  induction p generalizing i with
  | nil => exact ⟨i, hu, Reachable.refl _⟩
  | @cons a c b hadj _ ih =>
    obtain ⟨e, he, hev⟩ := gr_adj.1 hadj
    have hcS : c ∈ S := mem_edgesIn.1 (hB he) c (by rw [hev]; exact Sym2.mem_mk_right _ _)
    obtain ⟨j₀, hj₀⟩ := exists_emb_eq hcS
    obtain ⟨j, hj, hr⟩ := ih hj₀
    refine ⟨j, hj, Adj.reachable ?_ |>.trans hr⟩
    rw [pull_adj, hu, hj₀]
    exact hadj

/-! ### Spanning trees of `S` and Cayley's formula -/

open Classical in
/-- The edge sets inside `S` forming a spanning tree of `S`. -/
noncomputable def treesIn (S : Finset (Fin n)) : Finset (Finset (KEdge n)) :=
  (edgesIn S).powerset.filter (fun B => (pull S B).IsTree)

theorem mem_treesIn {S : Finset (Fin n)} {B : Finset (KEdge n)} :
    B ∈ treesIn S ↔ B ⊆ edgesIn S ∧ (pull S B).IsTree := by
  simp [treesIn]

/-- **Cayley's formula for `S`**: `S` has `k ^ (k - 2)` spanning trees, `k = |S| ≥ 1`. -/
theorem card_treesIn {S : Finset (Fin n)} (hk : 1 ≤ S.card) :
    (treesIn S).card = S.card ^ (S.card - 2) := by
  rw [← MatrixTree.cayley S.card hk, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun B => ⟨pull S B.1, (mem_treesIn.1 B.2).2⟩
      invFun := fun T => ⟨push S T.1, mem_treesIn.2 ⟨push_subset S T.1, by
        rw [pull_push]; exact T.2⟩⟩
      left_inv := fun B => Subtype.ext (push_pull (mem_treesIn.1 B.2).1)
      right_inv := fun T => Subtype.ext (pull_push S T.1) }

theorem card_of_mem_treesIn {S : Finset (Fin n)} {B : Finset (KEdge n)} (hB : B ∈ treesIn S) :
    B.card + 1 = S.card := by
  obtain ⟨hBS, hT⟩ := mem_treesIn.1 hB
  have := (isTree_iff_connected_and_card.1 hT).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rw [card_eq_ncard_pull hBS]
  exact this

theorem one_le_card_of_mem_treesIn {S : Finset (Fin n)} {B : Finset (KEdge n)}
    (hB : B ∈ treesIn S) : 1 ≤ S.card := by
  have := card_of_mem_treesIn hB
  omega

theorem edgesIn_eq_push_top (S : Finset (Fin n)) : edgesIn S = push S ⊤ := by
  ext e
  rw [push, mem_kedges, mem_edgesIn]
  obtain ⟨e, hediag⟩ := e
  induction e using Sym2.ind with
  | h u v =>
    have huv : u ≠ v := fun h => hediag (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    change (∀ x ∈ s(u, v), x ∈ S) ↔ ((⊤ : SimpleGraph (Fin S.card)).map (emb S)).Adj u v
    rw [map_adj]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := exists_emb_eq (h u (Sym2.mem_mk_left u v))
      obtain ⟨j, rfl⟩ := exists_emb_eq (h v (Sym2.mem_mk_right _ v))
      exact ⟨i, j, by rw [top_adj]; exact fun hij => huv (by rw [hij]), rfl, rfl⟩
    · rintro ⟨i, j, -, rfl, rfl⟩ x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact emb_mem S i
      · exact emb_mem S j

theorem card_edgesIn (S : Finset (Fin n)) : (edgesIn S).card = S.card.choose 2 := by
  classical
  rw [edgesIn_eq_push_top, card_push, ← coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem card_cross (S : Finset (Fin n)) : (cross S).card = S.card * (n - S.card) := by
  classical
  have hc : (Sᶜ).card = n - S.card := by rw [card_compl, Fintype.card_fin]
  rw [← hc, ← card_product]
  symm
  refine card_bij (fun p hp => (⟨s(p.1, p.2), ?_⟩ : KEdge n)) ?_ ?_ ?_
  · rw [mem_product, mem_compl] at hp
    intro h
    rw [Sym2.mk_isDiag_iff] at h
    exact hp.2 (h ▸ hp.1)
  · intro p hp
    rw [mem_product, mem_compl] at hp
    rw [mem_cross]
    exact ⟨⟨p.1, Sym2.mem_mk_left _ _, hp.1⟩, ⟨p.2, Sym2.mem_mk_right _ _, hp.2⟩⟩
  · intro p hp p' hp' h
    rw [mem_product, mem_compl] at hp hp'
    have h' : s(p.1, p.2) = s(p'.1, p'.2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.1) hp'.2
  · intro e he
    obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := mem_cross.1 he
    have hab : a ≠ b := fun h => hbS (h ▸ haS)
    refine ⟨(a, b), by rw [mem_product, mem_compl]; exact ⟨haS, hbS⟩, Subtype.ext ?_⟩
    exact ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩).symm

theorem card_dom (S : Finset (Fin n)) :
    (dom S).card = S.card.choose 2 + S.card * (n - S.card) := by
  rw [dom, card_union_of_disjoint (disjoint_edgesIn_cross S), card_edgesIn, card_cross]

/-! ### Components and edge configurations -/

theorem disjoint_cross_of_isComp {H : Finset (KEdge n)} {S : Finset (Fin n)} (h : IsComp H S) :
    Disjoint H (cross S) := by
  rw [Finset.disjoint_left]
  intro e he hc
  obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := mem_cross.1 hc
  have hab : a ≠ b := fun h => hbS (h ▸ haS)
  have hadj : (gr H).Adj a b := gr_adj.2 ⟨e, he, ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩)⟩
  exact hbS ((h.2 a haS b).1 hadj.reachable)

theorem inter_dom_of_isComp {H : Finset (KEdge n)} {S : Finset (Fin n)} (h : IsComp H S) :
    H ∩ dom S = H ∩ edgesIn S := by
  rw [dom, inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 (disjoint_cross_of_isComp h),
    union_empty]

theorem connected_pull_of_isComp {H : Finset (KEdge n)} {S : Finset (Fin n)} (h : IsComp H S) :
    (pull S (H ∩ edgesIn S)).Connected := by
  classical
  have hne : Nonempty (Fin S.card) := by
    obtain ⟨u, hu⟩ := h.1
    exact ⟨⟨0, card_pos.2 ⟨u, hu⟩⟩⟩
  refine Connected.mk fun i j => ?_
  -- walks of `gr H` from a vertex of `S` stay inside `S`
  have hstay : ∀ u ∈ S, ∀ v, (gr H).Reachable u v → (gr (H ∩ edgesIn S)).Reachable u v := by
    intro u hu v ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a c b hadj p ih =>
      have hc : c ∈ S := (h.2 a hu c).1 hadj.reachable
      refine (Adj.reachable ?_).trans (ih hc)
      obtain ⟨e, he, hev⟩ := gr_adj.1 hadj
      refine gr_adj.2 ⟨e, mem_inter.2 ⟨he, mem_edgesIn.2 fun x hx => ?_⟩, hev⟩
      rw [hev] at hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hu
      · exact hc
  have hr : (gr H).Reachable (emb S i) (emb S j) := (h.2 _ (emb_mem S i) _).2 (emb_mem S j)
  obtain ⟨j', hj', hr'⟩ := reach_lift inter_subset_right (hstay _ (emb_mem S i) _ hr)
  rwa [(emb S).injective hj'] at hr'

theorem card_le_of_isComp {H : Finset (KEdge n)} {S : Finset (Fin n)} (h : IsComp H S) :
    S.card ≤ (H ∩ edgesIn S).card + 1 := by
  have := (connected_pull_of_isComp h).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rwa [card_eq_ncard_pull inter_subset_right]

theorem card_ge_of_isComp {H : Finset (KEdge n)} {S : Finset (Fin n)} (h : IsComp H S)
    (hnt : H ∩ dom S ∉ treesIn S) : S.card ≤ (H ∩ edgesIn S).card := by
  have h1 := card_le_of_isComp h
  by_contra hlt
  push Not at hlt
  apply hnt
  rw [inter_dom_of_isComp h, mem_treesIn]
  refine ⟨inter_subset_right, isTree_iff_connected_and_card.2 ⟨connected_pull_of_isComp h, ?_⟩⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← card_eq_ncard_pull inter_subset_right]
  omega

theorem isComp_of_mem_treesIn {H : Finset (KEdge n)} {S : Finset (Fin n)}
    (h : H ∩ dom S ∈ treesIn S) : IsComp H S := by
  obtain ⟨hsub, hT⟩ := mem_treesIn.1 h
  have hk := one_le_card_of_mem_treesIn h
  have hnc : Disjoint H (cross S) := by
    rw [Finset.disjoint_left]
    intro e he hc
    have : e ∈ H ∩ dom S := mem_inter.2 ⟨he, cross_subset_dom S hc⟩
    exact Finset.disjoint_left.1 (disjoint_edgesIn_cross S) (hsub this) hc
  refine ⟨card_pos.1 (by omega), fun u hu v => ⟨fun huv => ?_, fun hv => ?_⟩⟩
  · obtain ⟨p⟩ := huv
    induction p with
    | nil => exact hu
    | @cons a c b hadj p ih =>
      apply ih
      obtain ⟨e, he, hev⟩ := gr_adj.1 hadj
      by_contra hc
      have hac : a ≠ c := hadj.ne
      exact Finset.disjoint_left.1 hnc he (mem_cross.2 ⟨⟨a, by rw [hev]; exact Sym2.mem_mk_left _ _, hu⟩,
        ⟨c, by rw [hev]; exact Sym2.mem_mk_right _ _, hc⟩⟩)
  · obtain ⟨i, rfl⟩ := exists_emb_eq hu
    obtain ⟨j, rfl⟩ := exists_emb_eq hv
    have := reach_pull (hT.connected.preconnected i j)
    exact reach_of_adj (fun a b hab => (gr_mono inter_subset_left hab).reachable) this

/-! ### Pointwise inequalities -/

/-- The `k`-sets `S` such that `S` is a component of `gr H` whose edges form a tree. -/
noncomputable def treeComps (H : Finset (KEdge n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard k).filter (fun S => H ∩ dom S ∈ treesIn S)

open Classical in
theorem compsCard_eq (H : Finset (KEdge n)) (k : ℕ) :
    compsCard H k = ((Finset.univ.powersetCard k).filter (IsComp H)).card := by
  rw [compsCard]
  apply congrArg Finset.card
  ext S
  simp only [mem_filter, mem_comps, mem_powersetCard, subset_univ, true_and]
  tauto

theorem card_treeComps_le (H : Finset (KEdge n)) (k : ℕ) :
    (treeComps H k).card ≤ compsCard H k := by
  classical
  rw [compsCard_eq, treeComps]
  exact card_le_card fun S hS => by
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, isComp_of_mem_treesIn hS.2⟩

/-- A component of size `k` is a tree component, or it contains `k` edges of `H`. -/
theorem compsCard_le (H : Finset (KEdge n)) (k : ℕ) :
    compsCard H k ≤ (treeComps H k).card +
      ∑ S ∈ Finset.univ.powersetCard k,
        (((edgesIn S).powersetCard k).filter (fun B => B ⊆ H)).card := by
  classical
  rw [compsCard_eq, treeComps, card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun S hS => ?_
  by_cases hc : IsComp H S
  · rw [if_pos hc]
    by_cases ht : H ∩ dom S ∈ treesIn S
    · rw [if_pos ht]; omega
    · rw [if_neg ht, zero_add]
      have hcard := card_ge_of_isComp hc ht
      rw [mem_powersetCard] at hS
      obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (hS.2 ▸ hcard)
      refine card_pos.2 ⟨B, mem_filter.2 ⟨mem_powersetCard.2 ⟨hB.trans inter_subset_right, hBc⟩,
        hB.trans inter_subset_left⟩⟩
  · rw [if_neg hc]; omega

/-- A component of size `k ≥ 1` contains `k - 1` edges of `H` and no crossing edge. -/
theorem compsCard_le_dom (H : Finset (KEdge n)) (k : ℕ) :
    compsCard H k ≤ ∑ S ∈ Finset.univ.powersetCard k,
      (((edgesIn S).powersetCard (k - 1)).filter
        (fun B => B ⊆ H ∧ Disjoint H (cross S))).card := by
  classical
  rw [compsCard_eq, card_filter]
  refine sum_le_sum fun S hS => ?_
  by_cases hc : IsComp H S
  · rw [if_pos hc]
    have hcard := card_le_of_isComp hc
    rw [mem_powersetCard] at hS
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (show k - 1 ≤ (H ∩ edgesIn S).card by omega)
    exact card_pos.2 ⟨B, mem_filter.2 ⟨mem_powersetCard.2 ⟨hB.trans inter_subset_right, hBc⟩,
      hB.trans inter_subset_left, disjoint_cross_of_isComp hc⟩⟩
  · rw [if_neg hc]; omega

/-- A component has no crossing edge. -/
theorem compsCard_le_isolated (H : Finset (KEdge n)) (k : ℕ) :
    compsCard H k ≤ ((Finset.univ.powersetCard k).filter
      (fun S => Disjoint H (cross S))).card := by
  classical
  rw [compsCard_eq]
  exact card_le_card fun S hS => by
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, disjoint_cross_of_isComp hS.2⟩

end FriezeZeta3
