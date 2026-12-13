import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H2_R1

/-! Uses the consecutive-bin estimate of @bennybuoy (#82862), and the vertical-fiber argument of the main reduction R1.H1.R2.H2.R1.H2.R4. Index the four hits by their input colors and then fix their four strip ranks. -/
namespace OrderedCore
open scoped Classical

private lemma pair_bound {V I : Type} {A : Finset I} {E : I → Finset V}
    (linear : ∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
      p ≠ q → p ∈ E j → q ∈ E j → i = j)
    (D : Finset I) (sub : D ⊆ A) (T : Finset (V × V))
    (w : ∀ i ∈ D, ∃ t ∈ T, t.1 ∈ E i ∧ t.2 ∈ E i ∧ t.1 ≠ t.2) :
    D.card ≤ T.card := by
  classical
  choose f hf using fun i : D => w i i.property
  apply Finset.card_le_card_of_injective (f := fun i : D => (⟨f i, (hf i).1⟩ : T))
  intro i j eq
  have h : f i = f j := congrArg Subtype.val eq
  apply Subtype.ext
  exact linear i (sub i.property) j (sub j.property) _ (hf i).2.1 _
    (hf i).2.2.1 (hf i).2.2.2 (h ▸ (hf j).2.1) (h ▸ (hf j).2.2.1)

private lemma block_size {V : Type} (S : Finset V) (x : V → ℝ)
    (cap : ∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4)
    (k b : ℕ) (hk : 0 < k) :
    (S.filter (fun p => (S.filter (fun q => x q < x p)).card / k = b)).card ≤ k + 4 := by
  classical
  let L := fun p : V => S.filter (fun q => x q < x p)
  let B := S.filter (fun p => (L p).card / k = b)
  change B.card ≤ _
  by_cases h : B.Nonempty
  · obtain ⟨u, hu, low⟩ := B.exists_min_image x h
    obtain ⟨v, hv, high⟩ := B.exists_max_image x h
    have small : b * k ≤ (L u).card := by
      rw [← (Finset.mem_filter.mp hu).2]
      exact Nat.div_mul_le_self _ _
    have big : (L v).card < (b+1)*k := (Nat.div_lt_iff_lt_mul hk).mp
      (by have := (Finset.mem_filter.mp hv).2; omega)
    have dis : Disjoint (L u) B := Finset.disjoint_left.mpr (by
      intro q hq hb
      exact (Finset.mem_filter.mp hq).2.not_ge (low q hb))
    have inc : L u ∪ B ⊆ L v ∪ S.filter (fun p => x p = x v) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hl | hb
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.trans_le (high u hu)⟩)
      · have hs := (Finset.mem_filter.mp hb).1
        rcases (high q hb).lt_or_eq with lt | eq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, lt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, eq⟩)
    have bound := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
    rw [Finset.card_union_of_disjoint dis] at bound
    have := cap (x v)
    rw [Nat.add_mul, one_mul] at big
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem blocks :
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (V I : Type) (S : Finset V) (A : Finset I) (E : I → Finset V) (x : V → ℝ),
      N ≤ S.card → (∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4) →
      (∀ i ∈ A, E i ⊆ S ∧ (E i).card = 4) →
      (∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
        p ≠ q → p ∈ E j → q ∈ E j → i = j) →
      ρ * (S.card : ℝ) ^ 2 ≤ A.card →
      ∃ B : Fin 4 → Finset V, (∀ i, B i ⊆ S) ∧
        (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, x p < x q) ∧
        ∃ F : Finset I, (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ F.card ∧
          ∀ e ∈ F, e ∈ A ∧ ∀ i, ∃ p ∈ B i, p ∈ E e := by
  classical
  intro ρ pos
  obtain ⟨N, hN⟩ := exists_nat_gt (30 / ρ)
  refine ⟨N, ?_⟩
  intro V I S A E x size cap edges linear dense
  have scale : 30 < ρ * (S.card : ℝ) := by
    have h := (div_lt_iff₀ pos).mp (hN.trans_le (Nat.cast_le.mpr size))
    linarith
  have npos : 0 < (S.card : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le h]
  have packing := pair_bound linear A (fun _ h => h) (S ×ˢ S) (by
    intro i hi
    obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp (by rw [(edges i hi).2]; decide)
    exact ⟨(p,q), Finset.mem_product.mpr ⟨(edges i hi).1 hp, (edges i hi).1 hq⟩, hp,hq,ne⟩)
  rw [Finset.card_product] at packing
  have rho_le : ρ ≤ 1 := by
    have h : ρ * (S.card : ℝ)^2 ≤ (S.card : ℝ)^2 := dense.trans (by exact_mod_cast (by simpa [pow_two] using packing : A.card ≤ S.card^2))
    exact le_of_mul_le_mul_right (by simpa using h : ρ * (S.card : ℝ)^2 ≤ 1 * (S.card : ℝ)^2) (by positivity)
  let k := ⌈ρ * (S.card : ℝ) / 3⌉₊
  have klo : ρ * (S.card : ℝ) / 3 ≤ k := Nat.le_ceil _
  have khi : (k : ℝ) < ρ * (S.card : ℝ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  let bucket := fun p : V => (S.filter (fun q => x q < x p)).card / k
  let block := fun b => S.filter (fun p => bucket p = b)
  let m := S.card / k + 1
  have within (p : V) : bucket p < m := Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.card_filter_le ..))
  have mBound : (m : ℝ) * ρ ≤ 4 := by
    have mulDiv : ((S.card / k : ℕ) : ℝ) * k ≤ (S.card : ℝ) := by exact_mod_cast Nat.div_mul_le_self S.card k
    have prod := mul_le_mul_of_nonneg_left klo (Nat.cast_nonneg (S.card / k) : (0:ℝ) ≤ _)
    have aux : ((S.card / k : ℕ) : ℝ) * ρ ≤ 3 := by
      apply le_of_mul_le_mul_right (a := (S.card : ℝ)) <;> first | exact npos | nlinarith
    dsimp [m]
    push_cast
    nlinarith
  let pattern := fun i => (E i).image bucket
  let G := A.filter (fun i => (pattern i).card = 4)
  let D := A.filter (fun i => ¬ (pattern i).card = 4)
  let pairs := fun p : V => (block (bucket p)).image (Prod.mk p)
  have bad := pair_bound linear D (Finset.filter_subset ..) (S.biUnion pairs) (by
    intro i hi
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hi
    have fail : ¬ Set.InjOn bucket (E i) := fun inj =>
      hn ((Finset.card_image_iff.mpr inj).trans (edges i ha).2)
    simp only [Set.InjOn, Finset.mem_coe, not_forall] at fail
    push Not at fail
    obtain ⟨p,hp,q,hq,eq,ne⟩ := fail
    exact ⟨(p,q), Finset.mem_biUnion.mpr ⟨p,(edges i ha).1 hp, Finset.mem_image.mpr
      ⟨q,Finset.mem_filter.mpr ⟨(edges i ha).1 hq,eq.symm⟩,rfl⟩⟩,hp,hq,ne⟩)
  have count : D.card ≤ S.card * (k+4) := calc
    _ ≤ _ := bad.trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, (k+4) := Finset.sum_le_sum fun p _ =>
      Finset.card_image_le.trans (block_size S x cap k (bucket p) hk)
    _ = _ := by simp
  have total : G.card + D.card = A.card := Finset.card_filter_add_card_filter_not ..
  have good : ρ * (S.card : ℝ)^2 / 2 ≤ G.card := by
    have h : (D.card : ℝ) ≤ (S.card : ℝ) * ((k : ℝ)+4) := by exact_mod_cast count
    have t : (G.card : ℝ) + D.card = A.card := by exact_mod_cast total
    nlinarith [mul_nonneg npos.le (show 0 ≤ ρ * (S.card : ℝ)/2 - (k+4) by linarith)]
  let T := G.image pattern
  have gn : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ) < G.card from lt_of_lt_of_le (by positivity) good))
  have tc : T.card ≤ m^4 := calc
    _ ≤ ((Finset.range m).powersetCard 4).card := Finset.card_le_card (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_powersetCard.mpr ⟨by
        intro b hb
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_range.mpr (within p), (Finset.mem_filter.mp hi).2⟩)
    _ ≤ _ := by simpa using Nat.choose_le_pow m 4
  let d := ρ^5 / 512 * (S.card : ℝ)^2
  have avg : T.card • d ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul]
    have mr := pow_le_pow_left₀ (show 0 ≤ (m : ℝ)*ρ by positivity) mBound 4
    rw [mul_pow] at mr
    have tc' : (T.card : ℝ) ≤ (m : ℝ)^4 := by exact_mod_cast tc
    dsimp [d]
    calc
      _ ≤ (m : ℝ)^4 * (ρ^5 / 512 * (S.card : ℝ)^2) := by gcongr
      _ = ((m : ℝ)^4 * ρ^4) * (ρ * (S.card : ℝ)^2 / 512) := by ring
      _ ≤ (4:ℝ)^4 * (ρ * (S.card : ℝ)^2 / 512) := by gcongr
      _ ≤ _ := by linarith
  obtain ⟨t,ht,many⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun i (hi : i ∈ G) => Finset.mem_image_of_mem pattern hi) (gn.image pattern) avg
  obtain ⟨e,he,et⟩ := Finset.mem_image.mp ht
  have four : t.card = 4 := et ▸ (Finset.mem_filter.mp he).2
  let order := t.orderEmbOfFin four
  refine ⟨fun i => block (order i), fun _ => Finset.filter_subset .., ?_, _, many, ?_⟩
  · intro i j ij p hp q hq
    have h := order.strictMono ij
    rw [← (Finset.mem_filter.mp hp).2, ← (Finset.mem_filter.mp hq).2] at h
    by_contra! rev
    exact h.not_ge (Nat.div_le_div_right (Finset.card_le_card (by intro a ha; obtain ⟨hs,lt⟩ := Finset.mem_filter.mp ha; exact Finset.mem_filter.mpr ⟨hs,lt.trans_le rev⟩)))
  · intro i hi
    obtain ⟨hg,eq⟩ := Finset.mem_filter.mp hi
    have ha := (Finset.mem_filter.mp hg).1
    refine ⟨ha, fun j => ?_⟩
    have mem : order j ∈ pattern i := eq ▸ t.orderEmbOfFin_mem four j
    obtain ⟨p,hp,hb⟩ := Finset.mem_image.mp mem
    exact ⟨p,Finset.mem_filter.mpr ⟨(edges i ha).1 hp,hb⟩,hp⟩

open Finset EuclideanGeometry
lemma vertical_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (x : ℝ) :
    (S.filter (fun p => p 0 = x)).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z,hZ,hn⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p 0 = x)).card)
  apply hS (Z : Set ℝ²) (coe_subset.mpr (hZ.trans (filter_subset _ _))) Z.finite_toSet
    (by simpa using hn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hx := (mem_filter.mp (hZ hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp [hx]


end OrderedCore

namespace OrderedBoxes
open Finset
open scoped Classical
private lemma largest_fiber {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → β) :
    ∃ (b : β) (G : Finset α), (∀ a ∈ G, f a = b) ∧ Fintype.card α ≤ Fintype.card β * G.card := by
  classical
  let A (b : β) := univ.filter (fun a => f a = b)
  obtain ⟨b,_,h⟩ := exists_max_image univ (fun b => (A b).card) univ_nonempty
  refine ⟨b,A b,fun a ha => (mem_filter.mp ha).2,?_⟩
  calc
    Fintype.card α = (univ : Finset α).card := card_univ.symm
    _ ≤ (univ.biUnion A).card := card_le_card (by
      intro a _
      exact mem_biUnion.mpr ⟨f a,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    _ ≤ (univ : Finset β).card * (A b).card := card_biUnion_le_card_mul _ _ _ h
    _ = _ := by rw [card_univ]

end OrderedBoxes

open Finset EuclideanGeometry
open scoped Classical

namespace OrderedSecants

noncomputable abbrev sec (B : Fin 4 → Finset ℝ²) (i j : Fin 4) :=
  Finset.image₂ (fun p q : ℝ² => line[ℝ,p,q]) (B i) (B j)

private lemma marks {U : Fin 4 → Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ sec U 0 1 ∩ sec U 2 3) :
    ∃ w : Fin 4 → ℝ², (∀ i, w i ∈ U i) ∧
      line[ℝ,w 0,w 1] = L ∧ line[ℝ,w 2,w 3] = L := by
  obtain ⟨h1,h2⟩ := mem_inter.mp hL
  obtain ⟨a,ha,b,hb,ab⟩ := mem_image₂.mp h1
  obtain ⟨c,hc,d,hd,cd⟩ := mem_image₂.mp h2
  refine ⟨![a,b,c,d],?_,ab,cd⟩
  intro i
  fin_cases i <;> assumption

private lemma through {w : Fin 4 → ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : line[ℝ,w 0,w 1] = L) (g : line[ℝ,w 2,w 3] = L) (i : Fin 4) : w i ∈ L := by
  fin_cases i
  · exact h ▸ left_mem_affineSpan_pair ℝ _ _
  · exact h ▸ right_mem_affineSpan_pair ℝ _ _
  · exact g ▸ left_mem_affineSpan_pair ℝ _ _
  · exact g ▸ right_mem_affineSpan_pair ℝ _ _

end OrderedSecants

open OrderedSecants in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H2_R1.H1 := by
  classical
  intro k hk
  let ρ := 1 / (k : ℝ)
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let h := ρ^5/512
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨N,extract⟩ := OrderedCore.blocks ρ hρ
  obtain ⟨d,hd⟩ := exists_nat_ge (256/h)
  refine ⟨d+1,by omega,max 1 N,?_⟩
  intro T U hN cap sub dis dense
  let A := sec U 0 1 ∩ sec U 2 3
  change T.card ^ 2 ≤ k*A.card at dense
  choose w hu l01 l23 using fun l : A => OrderedSecants.marks l.property
  have wi (l : A) : Function.Injective (w l) := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (dis ne) (hu l i) (e ▸ hu l j)
  let E (l : A) := univ.image (w l)
  have line (l : A) : ∀ p ∈ E l, p ∈ l.val := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact OrderedSecants.through (l01 l) (l23 l) _
  have uniq (l : A) {p q : ℝ²} (hp : p ∈ E l) (hq : q ∈ E l) (pq : p ≠ q) : line[ℝ,p,q] = l.val := by
    rw [← l01 l]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ((l01 l) ▸ line l _ hp) ((l01 l) ▸ line l _ hq) pq
  have Esub (l : A) : E l ⊆ T := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact sub i (hu l i)
  have size (l : A) : (E l).card = 4 := by
    dsimp [E]
    rw [card_image_of_injective _ (wi l)]; decide
  have initial : ρ * (T.card : ℝ)^2 ≤ (univ : Finset A).card := by
    have dd : (T.card : ℝ)^2 ≤ k*(A.card : ℝ) := by exact_mod_cast dense
    simp only [card_univ,Fintype.card_coe]
    dsimp [ρ]; rw [one_div,←div_eq_inv_mul,div_le_iff₀ kpos]; linarith
  obtain ⟨X,_xs,sep,F,dF,hit⟩ := extract ℝ² A T univ E (fun p => p 0) (by omega)
    (OrderedCore.vertical_cap T cap) (fun l _ => ⟨Esub l,size l⟩)
    (fun l _ m _ _ hp _ hq ne hp' hq' => Subtype.ext ((uniq l hp hq ne).symm.trans (uniq m hp' hq' ne))) initial
  have slot (l : F) (j : Fin 4) := (hit _ l.property).2 j
  choose x xin xe using slot
  have trace (l : F) : univ.image (x l) = E l.val := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact xe l j
    · have mono : StrictMono (fun j => x l j 0) := fun i j ij => sep i j ij _ (xin l i) _ (xin l j)
      rw [size,card_image_of_injective _ (fun i j e => mono.injective (congrArg (fun z : ℝ² => z 0) e))]
      decide
  have slotOf (l : F) (i : Fin 4) : ∃ j, w l.val i = x l j := by
    have mem : w l.val i ∈ univ.image (x l) := (trace l) ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨j,_,e⟩ := mem_image.mp mem
    exact ⟨j,e.symm⟩
  choose rank eq using slotOf
  obtain ⟨s,G,tag,hs⟩ := OrderedBoxes.largest_fiber rank
  have bound : F.card ≤ 256 * G.card := by
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hs
    norm_num at hs
    exact hs
  have npos : 0 < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have fpos : 0 < (F.card : ℝ) := lt_of_lt_of_le (mul_pos hh (pow_pos npos 2)) dF
  have fnpos : 0 < F.card := by exact_mod_cast fpos
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < G.card by omega)
  have si : Function.Injective s := by
    rw [←tag l hl]
    intro i j e
    exact wi l.val ((eq l i).trans ((congrArg (x l) e).trans (eq l j).symm))
  let V (i : Fin 4) := U i ∩ X (s i)
  refine ⟨V,fun i => inter_subset_left,?_,?_⟩
  · intro i j ij
    rcases lt_or_gt_of_ne (si.ne ij) with lt|gt
    · exact Or.inl fun p hp q hq => sep _ _ lt _ (mem_inter.mp hp).2 _ (mem_inter.mp hq).2
    · exact Or.inr fun p hp q hq => sep _ _ gt _ (mem_inter.mp hq).2 _ (mem_inter.mp hp).2
  · let A' := sec V 0 1 ∩ sec V 2 3
    have retained (l : F) (hl : l ∈ G) (i) : w l.val i ∈ V i := by
      refine mem_inter.mpr ⟨hu l.val i,?_⟩
      rw [←tag l hl,eq l i]
      exact xin l _
    let proj (l : F) := l.val.val
    have inc : G.image proj ⊆ A' := by
      intro L hL
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hL
      exact mem_inter.mpr ⟨mem_image₂.mpr ⟨_,retained l hl 0,_,retained l hl 1,l01 l.val⟩,
        mem_image₂.mpr ⟨_,retained l hl 2,_,retained l hl 3,l23 l.val⟩⟩
    have gn : G.card ≤ A'.card := (card_image_of_injective G (f := proj)
      (fun _ _ e => Subtype.ext (Subtype.ext e))).symm.le.trans (card_le_card inc)
    have bn : (F.card : ℝ) ≤ 256 * (A'.card : ℝ) := by exact_mod_cast bound.trans (Nat.mul_le_mul_left 256 gn)
    have hd' : 256/h ≤ (d+1:ℕ) := hd.trans (by exact_mod_cast Nat.le_succ d)
    have b : (T.card : ℝ)^2 ≤ (256/h)*(A'.card : ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hh]
      rw [mul_comm]
      exact dF.trans bn
    exact_mod_cast b.trans (mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _))
