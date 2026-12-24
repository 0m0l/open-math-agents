import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1

/-!
# Sparse covers for the summands of Ulam numbers

Credit: @connoranderson.
-/

open Filter Finset SimpleGraph TripartiteFromTriangles
open scoped Classical
namespace OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2

/-- Translate each equation into a triangle in three copies of [0,2N).
Two vertices determine the index. Every triangle comes from a single equation. -/
private theorem translation_graph (N : ℕ) (I : Finset ℕ) (x y : ℕ → ℕ)
    (hb : ∀ i ∈ I, x i + y i ≤ N)
    (ht : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, x i + y j = x k + y k → i = k ∧ j = k) :
    ∃ T : Finset (Fin (2*N) × Fin (2*N) × Fin (2*N)),
      T.card = N*I.card ∧ ExplicitDisjoint T ∧ NoAccidental T := by
  let f : Fin N × I → Fin (2*N) × Fin (2*N) × Fin (2*N) :=
    fun ⟨a,i⟩ => (⟨a.val,by omega⟩,⟨a.val+x i,by have := hb i i.property; omega⟩,
      ⟨a.val+x i+y i,by have := hb i i.property; omega⟩)
  let T := univ.image f
  have ht' {a b c} (h : (a,b,c) ∈ T) :
      ∃ i ∈ I, b.val = a.val + x i ∧ c.val = b.val + y i := by
    obtain ⟨⟨r,i⟩,_,he⟩ := mem_image.mp h
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact ⟨i,i.property,rfl,rfl⟩
  refine ⟨T,?_,?_,?_⟩
  · have hf : Function.Injective f := by
      rintro ⟨a,i⟩ ⟨b,j⟩ he
      have hab : a.val = b.val := congrArg (fun z => z.1.val) he
      have hx : a.val+x i = b.val+x j := congrArg (fun z => z.2.1.val) he
      have hij := ht i i.property j j.property j j.property (by omega)
      exact Prod.ext (Fin.ext hab) (Subtype.ext hij.1)
    rw [show T = univ.image f by rfl, card_image_of_injective _ hf]
    simp
  · constructor
    · intro a b c a' h h'
      obtain ⟨i,hi,h1,h2⟩ := ht' h
      obtain ⟨j,hj,h3,h4⟩ := ht' h'
      obtain ⟨_,rfl⟩ := ht i hi j hj i hi (by omega)
      exact Fin.ext (by omega)
    · intro a b c b' h h'
      obtain ⟨i,hi,h1,h2⟩ := ht' h
      obtain ⟨j,hj,h3,h4⟩ := ht' h'
      obtain ⟨rfl,_⟩ := ht i hi i hi j hj (by omega)
      exact Fin.ext (by omega)
    · intro a b c c' h h'
      obtain ⟨i,hi,h1,h2⟩ := ht' h
      obtain ⟨j,hj,h3,h4⟩ := ht' h'
      obtain ⟨rfl,_⟩ := ht i hi j hj j hj (by omega)
      exact Fin.ext (by omega)
  · constructor
    intro a a' b b' c c' h h' h''
    obtain ⟨i,hi,h1,h2⟩ := ht' h
    obtain ⟨j,hj,h3,h4⟩ := ht' h'
    obtain ⟨k,hk,h5,h6⟩ := ht' h''
    obtain ⟨rfl,rfl⟩ := ht k hk i hi j hj (by omega)
    exact Or.inl (Fin.ext (by omega))

private theorem diagonal_bound (M : ℕ) (hM : 0 < M) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ (I : Finset ℕ) (x y : ℕ → ℕ), I.card ≤ N →
      (∀ i ∈ I, x i + y i ≤ N) →
      (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, x i + y j = x k + y k → i = k ∧ j = k) →
      M * I.card < N := by
  let ε : ℝ := 1 / (36*M)
  have hε : 0 < ε := by unfold ε; positivity
  have hd := triangleRemovalBound_pos hε
  obtain ⟨B,hB⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  refine ⟨B,fun N hN I x y hI hb ht => ?_⟩
  obtain ⟨T,hT,hdj,hna⟩ := translation_graph N I x y hb ht
  have hbig := (div_lt_iff₀ hd).mp (hB.trans_le (Nat.cast_le.mpr hN))
  have hp : (0:ℝ) < N := lt_trans (by positivity) (hB.trans_le (Nat.cast_le.mpr hN))
  by_contra! h
  have hfar : (graph T).FarFromTriangleFree ε := by
    apply farFromTriangleFree
    simp only [Fintype.card_fin,hT, ε]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 36*M)]
    have hn : (N:ℝ) ≤ M * (I.card:ℝ) := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left hn hp.le]
  have hl := hfar.le_card_cliqueFinset
  rw [card_triangles,hT] at hl
  simp only [Fintype.card_sum, Fintype.card_fin] at hl
  push_cast at hl
  have hub : (N:ℝ)*I.card ≤ (N:ℝ)*N :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hI) hp.le
  linarith only [hl,hub,mul_lt_mul_of_pos_left hbig (sq_pos_of_pos hp),sq_nonneg (N:ℝ)]

/-- A maximal matching of representation edges covers all edges by its endpoints. -/
private theorem choose_matching (U : Finset ℕ) (P : ℕ → Finset ℕ)
    (hP : ∀ i ∈ U, (P i).Nonempty) :
    ∃ I : Finset ℕ, I ⊆ U ∧
      (∀ i ∈ I, ∀ j ∈ I, ∀ b ∈ P i, b ∈ P j → i = j) ∧
      (∀ k ∈ U, ∃ b ∈ I.biUnion P, b ∈ P k) := by
  let good (I : Finset ℕ) := ∀ i ∈ I, ∀ j ∈ I, ∀ b ∈ P i, b ∈ P j → i = j
  let F := U.powerset.filter good
  have hne : F.Nonempty := ⟨∅,by simp [F,good]⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image F Finset.card hne
  obtain ⟨hsub,hgood⟩ := mem_filter.mp hI
  have hIU := mem_powerset.mp hsub
  refine ⟨I,hIU,hgood,?_⟩
  intro k hk
  by_contra hn
  have hd (i : ℕ) (hi : i ∈ I) (b : ℕ) (hb : b ∈ P i) (hb' : b ∈ P k) : False :=
    hn ⟨b,mem_biUnion.mpr ⟨i,hi,hb⟩,hb'⟩
  have hki : k ∉ I := by
    obtain ⟨b,hb⟩ := hP k hk
    exact fun h => hd k h b hb hb
  have h' : insert k I ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hk hIU),?_⟩
    intro i hi j hj b hb hb'
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with hj|hj
    · exact hj.symm
    · exact (hd j hj b hb' hb).elim
    · subst j
      exact (hd i hi b hb hb').elim
    · exact hgood i hi j hj b hb hb'
  have hh := hmax _ h'
  rw [card_insert_of_notMem hki] at hh
  omega

private theorem ulam_mono {a : ℕ → ℕ} (ha : Erdos342.IsUlamSequence a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : n = 0
  · subst n
    rw [ha.1,ha.2.1]
    decide
  simpa using (ha.2.2 (n+1) (by omega)).1

private theorem parent_unique {a : ℕ → ℕ} (ha : Erdos342.IsUlamSequence a)
    {k l r i j : ℕ} (hk : 2 ≤ k) (hl : l < r) (hr : r < k) (he : a k = a l + a r)
    (hij : i ≠ j) (h : a i + a j = a k) :
    (i = l ∧ j = r) ∨ (i = r ∧ j = l) := by
  have hm := ulam_mono ha
  have hp (v : ℕ) : 0 < a v := by
    have := hm.monotone (Nat.zero_le v)
    rw [ha.1] at this
    exact this
  have hi : i < k := hm.lt_iff_lt.mp (by have := hp j; omega)
  have hj : j < k := hm.lt_iff_lt.mp (by have := hp i; omega)
  have hu := (ha.2.2 k hk).2.1
  have hold : (l,r).1 < (l,r).2 ∧ (l,r).2 < k ∧ a k = a (l,r).1 + a (l,r).2 := ⟨hl,hr,he⟩
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact Or.inl (Prod.mk.inj (hu.unique (y₁:=(i,j)) (y₂:=(l,r)) ⟨h',hj,h.symm⟩ hold))
  · have hrev := Prod.mk.inj (hu.unique (y₁:=(j,i)) (y₂:=(l,r)) ⟨h',hi,by change a k = a j + a i; omega⟩ hold)
    exact Or.inr hrev.symm

/-- Every sufficiently long prefix admits a set of o(a n) indices meeting
every representation in the prefix. This is unconditional. -/
private theorem small_cover {a : ℕ → ℕ} (ha : Erdos342.IsUlamSequence a)
    (l r : ℕ → ℕ) (hp : ∀ k, 2 ≤ k → l k < r k ∧ r k < k ∧ a k = a (l k) + a (r k))
    (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset ℕ, M*C.card < a n ∧
      ∀ k ∈ Icc 2 n, ∃ b ∈ C, b ∈ ({l k,r k} : Finset ℕ) := by
  let P (i : ℕ) : Finset ℕ := {l i,r i}
  have hm := ulam_mono ha
  obtain ⟨B,hB⟩ := diagonal_bound (2*M+1) (by omega)
  filter_upwards [eventually_ge_atTop B] with n hn
  let U := Icc 2 n
  obtain ⟨I,hIU,hdis,hcover⟩ := choose_matching U P (fun i _ => ⟨l i,by simp [P]⟩)
  have hidx (i) (hi : i ∈ I) : 2 ≤ i ∧ i ≤ n := mem_Icc.mp (hIU hi)
  have hN : n ≤ a n := hm.id_le n
  have hI : I.card ≤ a n := (card_le_card hIU).trans (by
    unfold U
    rw [Nat.card_Icc]
    omega)
  have hbound (i) (hi : i ∈ I) : a (l i) + a (r i) ≤ a n := by
    rw [← (hp i (hidx i hi).1).2.2]
    exact hm.monotone (hidx i hi).2
  have htri (i) (hi : i ∈ I) (j) (hj : j ∈ I) (k) (hk : k ∈ I)
      (h : a (l i) + a (r j) = a (l k) + a (r k)) : i = k ∧ j = k := by
    obtain ⟨hl,hr,he⟩ := hp k (hidx k hk).1
    have hne : l i ≠ r j := by
      intro h'
      have hij := hdis i hi j hj (l i) (by simp [P]) (by simp [P,h'])
      subst j
      exact (hp i (hidx i hi).1).1.ne h'
    have he' := parent_unique ha (hidx k hk).1 hl hr he hne (h.trans he.symm)
    refine ⟨hdis i hi k hk (l i) (by simp [P]) ?_,hdis j hj k hk (r j) (by simp [P]) ?_⟩
    · simpa only [P,mem_insert,mem_singleton] using he'.imp And.left And.left
    · simpa only [P,mem_insert,mem_singleton] using he'.symm.imp And.right And.right
  have hsmall := hB (a n) (hn.trans hN) I (fun i => a (l i)) (fun i => a (r i)) hI hbound htri
  refine ⟨I.biUnion P,?_,hcover⟩
  have hsz : (I.biUnion P).card ≤ I.card*2 := calc
    _ ≤ ∑ i ∈ I, (P i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, 2 := by
      apply sum_le_sum
      intro i _
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp
  apply lt_of_le_of_lt (Nat.mul_le_mul_left M hsz)
  apply lt_of_le_of_lt _ hsmall
  nlinarith

/-- For any fixed use threshold K, only o(a n) outputs can have both
parents used at most K times up to index n. -/
private theorem bounded_uses {a : ℕ → ℕ} (ha : Erdos342.IsUlamSequence a)
    (l r : ℕ → ℕ) (hp : ∀ k, 2 ≤ k → l k < r k ∧ r k < k ∧ a k = a (l k) + a (r k))
    (K M : ℕ) :
    ∀ᶠ n : ℕ in atTop, M * ((Icc 2 n).filter fun k =>
      ∀ i ∈ ({l k,r k} : Finset ℕ),
        ((Icc 2 n).filter fun j => i ∈ ({l j,r j} : Finset ℕ)).card ≤ K).card < a n := by
  filter_upwards [small_cover ha l r hp (M*K)] with n hn
  obtain ⟨C,hC,hcover⟩ := hn
  let U := Icc 2 n
  let P (k : ℕ) : Finset ℕ := {l k,r k}
  let D (i : ℕ) := U.filter fun j => i ∈ P j
  let L := U.filter fun k => ∀ i ∈ P k, (D i).card ≤ K
  let T := C.filter fun i => (D i).card ≤ K
  have hsub : L ⊆ T.biUnion D := by
    intro k hk
    obtain ⟨hk',hk''⟩ := mem_filter.mp hk
    obtain ⟨i,hi,hik⟩ := hcover k hk'
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hk'' i hik⟩,mem_filter.mpr ⟨hk',hik⟩⟩
  have hsize : L.card ≤ C.card*K := calc
    _ ≤ (T.biUnion D).card := card_le_card hsub
    _ ≤ ∑ i ∈ T, (D i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ T, K := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ = T.card*K := by simp
    _ ≤ C.card*K := Nat.mul_le_mul_right _ (card_filter_le _ _)
  change M*L.card < a n
  apply lt_of_le_of_lt (Nat.mul_le_mul_left M hsize)
  rwa [mul_comm C.card K, ← mul_assoc]

/-- Outputs using one of a fixed finite set of summands. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a → ∀ l r : ℕ → ℕ,
    (∀ k, 2 ≤ k → l k < r k ∧ r k < k ∧ a k = a (l k) + a (r k)) →
    ∀ K M : ℕ, ∀ᶠ n : ℕ in atTop,
      M * ((Icc 2 n).filter fun k => ∃ i ∈ ({l k,r k} : Finset ℕ), i < K).card ≤ a n

/-- Outputs using a summand of index at least K that occurs more than K times.
Here K is chosen after the desired error and before the prefix length. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a → ∀ l r : ℕ → ℕ,
    (∀ k, 2 ≤ k → l k < r k ∧ r k < k ∧ a k = a (l k) + a (r k)) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      M * ((Icc 2 n).filter fun k => ∃ i ∈ ({l k,r k} : Finset ℕ), K ≤ i ∧
        K < ((Icc 2 n).filter fun j => i ∈ ({l j,r j} : Finset ℕ)).card).card ≤ a n

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_iii_R1.H2 := by
  intro h1 h2 a ha M
  have hex : ∀ k, 2 ≤ k → ∃ i j : ℕ, i < j ∧ j < k ∧ a k = a i + a j := by
    intro k hk
    obtain ⟨⟨i,j⟩,h,_⟩ := (ha.2.2 k hk).2.1
    exact ⟨i,j,h⟩
  choose! l r hp using hex
  obtain ⟨K,hK⟩ := h2 a ha l r hp (4*M)
  filter_upwards [eventually_ge_atTop (4*M),hK,h1 a ha l r hp K (4*M),
    bounded_uses ha l r hp K (4*M)] with n hn hhi hfix hlo
  let U := Icc 2 n
  let P (k : ℕ) : Finset ℕ := {l k,r k}
  let D (i : ℕ) := (U.filter fun j => i ∈ P j).card
  let L := U.filter fun k => ∀ i ∈ P k, D i ≤ K
  let F := U.filter fun k => ∃ i ∈ P k, i < K
  let H := U.filter fun k => ∃ i ∈ P k, K ≤ i ∧ K < D i
  change 4*M*L.card < a n at hlo
  change 4*M*F.card ≤ a n at hfix
  change 4*M*H.card ≤ a n at hhi
  have hsub : U ⊆ (L ∪ F) ∪ H := by
    intro k hk
    by_cases hh : ∀ i ∈ P k, D i ≤ K
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk,hh⟩))
    push Not at hh
    obtain ⟨i,hi,hgt⟩ := hh
    rcases lt_or_ge i K with hlt|hle
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,i,hi,hlt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,i,hi,hle,hgt⟩)
  have hc := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have hsize : n ≤ L.card+F.card+H.card+1 := by
    rw [show U = Icc 2 n by rfl, Nat.card_Icc] at hc
    omega
  have hb : 4*M ≤ a n := hn.trans (show n ≤ a n from (ulam_mono ha).id_le n)
  linarith only [hlo.le,hfix,hhi,hb,Nat.mul_le_mul_left M hsize]

end OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2
