import OMAStatements.S_mo_48221
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

section general
variable {m : ℕ} {A : Type*} [AddCommGroup A]

def sg (J : Finset (Fin m)) (j : Fin m) : ℤ := (-1) ^ (J.filter (· < j)).card

def Dg (F : Finset (Fin m) → A) (J : Finset (Fin m)) : A := ∑ j ∈ J, sg J j • F (J.erase j)

open Classical in
noncomputable def Hg (j0 : Fin m) (F : Finset (Fin m) → A) (I : Finset (Fin m)) : A :=
  if j0 ∈ I then 0 else sg (insert j0 I) j0 • F (insert j0 I)

def ind (b : Prop) [Decidable b] : ℕ := if b then 1 else 0

theorem card_filter_erase (K : Finset (Fin m)) (k j : Fin m) (hk : k ∈ K) :
    (K.filter (· < j)).card = ((K.erase k).filter (· < j)).card + ind (k < j) := by
  rw [Finset.filter_erase]
  unfold ind
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hk, h⟩)]
    have : 0 < (K.filter (· < j)).card := Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (s := K.filter (· < j)) (a := k)
      (fun hm => h (Finset.mem_filter.1 hm).2)]
    rfl

theorem card_filter_insert (I : Finset (Fin m)) (j0 j : Fin m) (h0 : j0 ∉ I) :
    ((insert j0 I).filter (· < j)).card = (I.filter (· < j)).card + ind (j0 < j) := by
  rw [Finset.filter_insert]
  unfold ind
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => h0 (Finset.mem_filter.1 hm).1)]
  · rfl

theorem sg_sq (J : Finset (Fin m)) (j : Fin m) : sg J j * sg J j = 1 := by
  unfold sg; rw [← pow_add, ← two_mul, pow_mul]; simp

theorem ind_swap (k j : Fin m) (h : k ≠ j) :
    (-1 : ℤ) ^ ind (k < j) + (-1 : ℤ) ^ ind (j < k) = 0 := by
  unfold ind
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [if_pos h1, if_neg (not_lt.2 h1.le)]; norm_num
  · rw [if_neg (not_lt.2 h1.le), if_pos h1]; norm_num

theorem sg_erase (K : Finset (Fin m)) (k j : Fin m) (hk : k ∈ K) :
    sg (K.erase k) j = sg K j * (-1) ^ ind (k < j) := by
  unfold sg
  rw [card_filter_erase K k j hk, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem DD (F : Finset (Fin m) → A) (K : Finset (Fin m)) : Dg (Dg F) K = 0 := by
  unfold Dg
  have e : ∑ k ∈ K, sg K k • ∑ j ∈ K.erase k, sg (K.erase k) j • F ((K.erase k).erase j) =
      ∑ p ∈ K.offDiag, (sg K p.1 * sg K p.2 * (-1) ^ ind (p.1 < p.2)) • F ((K.erase p.1).erase p.2) := by
    have hod : K.offDiag = (K ×ˢ K).filter (fun a => a.1 ≠ a.2) := by
      ext a; simp [Finset.mem_offDiag, and_assoc]
    rw [hod, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    have hsplit : ∀ (g : Fin m → A), ∑ j ∈ K.erase k, g j = ∑ j ∈ K, if k ≠ j then g j else 0 := by
      intro g; rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [Finset.smul_sum, hsplit]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hkj : k = j
    · simp [hkj]
    · simp only [ne_eq, hkj, not_false_eq_true, if_true]
      rw [smul_smul, sg_erase K k j hk]; congr 1; ring
  rw [e]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_offDiag] at hp
    simp only
    rw [Finset.erase_right_comm, ← add_smul]
    have := ind_swap p.1 p.2 hp.2.2
    have e2 : sg K p.1 * sg K p.2 * (-1) ^ ind (p.1 < p.2) + sg K p.2 * sg K p.1 * (-1) ^ ind (p.2 < p.1)
        = sg K p.1 * sg K p.2 * ((-1) ^ ind (p.1 < p.2) + (-1) ^ ind (p.2 < p.1)) := by ring
    rw [e2, this, mul_zero, zero_smul]
  · intro p hp _ h
    rw [Finset.mem_offDiag] at hp
    exact hp.2.2 (Prod.ext_iff.1 h).1.symm
  · intro p hp
    rw [Finset.mem_offDiag] at hp ⊢
    exact ⟨hp.2.1, hp.1, fun h => hp.2.2 h.symm⟩
  · intro p _; rfl

theorem DH (j0 : Fin m) (F : Finset (Fin m) → A) (I : Finset (Fin m)) :
    Dg (Hg j0 F) I + Hg j0 (Dg F) I = F I := by
  classical
  unfold Dg Hg
  by_cases h0 : j0 ∈ I
  · rw [if_pos h0, add_zero]
    rw [Finset.sum_eq_single j0]
    · rw [if_neg (Finset.notMem_erase j0 I), Finset.insert_erase h0, smul_smul, sg_sq, one_smul]
    · intro j hj hne
      rw [if_pos (Finset.mem_erase.2 ⟨fun h => hne h.symm, h0⟩), smul_zero]
    · intro h; exact absurd h0 h
  · rw [if_neg h0]
    simp only []
    rw [Finset.sum_insert h0, Finset.erase_insert h0, smul_add, smul_smul, sg_sq, one_smul]
    rw [add_comm (F I), ← add_assoc]
    conv_rhs => rw [← zero_add (F I)]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    have hj0 : j0 ≠ j := fun h => h0 (h ▸ hj)
    have hn : j0 ∉ I.erase j := fun h => h0 (Finset.mem_of_mem_erase h)
    rw [if_neg hn, smul_smul, smul_smul]
    have e1 : (insert j0 I).erase j = insert j0 (I.erase j) := Finset.erase_insert_of_ne hj0
    rw [e1, ← add_smul]
    have s1 : sg (insert j0 I) j = sg I j * (-1) ^ ind (j0 < j) := by
      unfold sg; rw [card_filter_insert I j0 j h0, pow_add]
    have s2 : sg (insert j0 I) j0 = sg (insert j0 (I.erase j)) j0 * (-1) ^ ind (j < j0) := by
      have := sg_erase (insert j0 I) j j0 (Finset.mem_insert_of_mem hj)
      rw [e1] at this
      rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    rw [s1, s2]
    have := ind_swap j j0 hj0.symm
    have e2 : sg I j * sg (insert j0 (I.erase j)) j0 +
        sg (insert j0 (I.erase j)) j0 * (-1) ^ ind (j < j0) * (sg I j * (-1) ^ ind (j0 < j)) =
        sg I j * sg (insert j0 (I.erase j)) j0 *
          (1 + (-1) ^ ind (j < j0) * (-1) ^ ind (j0 < j)) := by ring
    rw [e2]
    have e3 : (1 : ℤ) + (-1) ^ ind (j < j0) * (-1) ^ ind (j0 < j) = 0 := by
      unfold ind
      rcases lt_or_gt_of_ne hj0 with h1 | h1
      · rw [if_neg (not_lt.2 h1.le), if_pos h1]; norm_num
      · rw [if_pos h1, if_neg (not_lt.2 h1.le)]; norm_num
    rw [e3, mul_zero, zero_smul]

end general
end OMA.S_mo_48221.Pf
namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

section stalk
variable {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X)

open Classical in
noncomputable def extS {p : ℕ} (f : GermCochain S A x p) (I : Finset (Fin m)) : A :=
  if h : I.card = p ∧ ∀ i ∈ I, x ∈ S i then f ⟨I, h⟩ else 0

theorem extS_val {p : ℕ} (f : GermCochain S A x p) (I : {I : Finset (Fin m) // I.card = p ∧ ∀ i ∈ I, x ∈ S i}) :
    extS S x f I.1 = f I := by
  unfold extS; rw [dif_pos I.2]

theorem stalk_eq (p : ℕ) (f : GermCochain S A x p) (J) : germCoboundary S A x p f J = Dg (extS S x f) J.1 := by
  show ∑ j ∈ J.1.attach, ((-1 : ℤ) ^ (J.1.filter (· < j.1)).card) • f _ = _
  rw [Dg, ← Finset.sum_attach J.1 (fun j => sg J.1 j • extS S x f (J.1.erase j))]
  apply Finset.sum_congr rfl
  intro j _
  unfold sg extS
  rw [dif_pos]

theorem Dg_congr {G G' : Finset (Fin m) → A} (K : Finset (Fin m))
    (h : ∀ k ∈ K, G (K.erase k) = G' (K.erase k)) : Dg G K = Dg G' K := by
  unfold Dg
  exact Finset.sum_congr rfl (fun k hk => by rw [h k hk])

theorem valid_erase {p : ℕ} (K : {I : Finset (Fin m) // I.card = p + 1 ∧ ∀ i ∈ I, x ∈ S i})
    (k : Fin m) (hk : k ∈ K.1) : (K.1.erase k).card = p ∧ ∀ i ∈ K.1.erase k, x ∈ S i :=
  ⟨by rw [Finset.card_erase_of_mem hk, K.2.1]; simp,
    fun i hi => K.2.2 i (Finset.mem_of_mem_erase hi)⟩

theorem ext_stalk (p : ℕ) (f : GermCochain S A x p) (I : Finset (Fin m))
    (hI : I.card = p + 1 ∧ ∀ i ∈ I, x ∈ S i) :
    extS S x (germCoboundary S A x p f) I = Dg (extS S x f) I := by
  rw [show I = (⟨I, hI⟩ : {I : Finset (Fin m) // I.card = p + 1 ∧ ∀ i ∈ I, x ∈ S i}).1 from rfl,
    extS_val, stalk_eq]

theorem stalk_sq (p : ℕ) : (germCoboundary S A x (p + 1)).comp (germCoboundary S A x p) = 0 := by
  refine AddMonoidHom.ext (fun f => ?_)
  funext K
  show germCoboundary S A x (p + 1) (germCoboundary S A x p f) K = 0
  rw [stalk_eq]
  rw [Dg_congr K.1 (G' := Dg (extS S x f))]
  · exact DD _ _
  · intro k hk
    exact ext_stalk S x p f _ (valid_erase S x K k hk)

theorem stalk_exact_out (hx : x ∉ outsideAll S) (p : ℕ) :
    (germCoboundary S A x (p + 1)).ker ≤ (germCoboundary S A x p).range := by
  obtain ⟨j0, hj0⟩ : ∃ j0, x ∈ S j0 := by
    by_contra h
    push Not at h
    exact hx h
  intro g hg
  rw [AddMonoidHom.mem_ker] at hg
  refine ⟨fun I => Hg j0 (extS S x g) I.1, ?_⟩
  funext J
  rw [stalk_eq]
  rw [Dg_congr J.1 (G' := Hg j0 (extS S x g))]
  · have := DH j0 (extS S x g) J.1
    have h2 : Hg j0 (Dg (extS S x g)) J.1 = 0 := by
      unfold Hg
      split_ifs with hj
      · rfl
      · have hv : (insert j0 J.1).card = p + 1 + 1 ∧ ∀ i ∈ insert j0 J.1, x ∈ S i :=
          ⟨by rw [Finset.card_insert_of_notMem hj, J.2.1],
           fun i hi => by
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact hj0
            · exact J.2.2 i hi⟩
        have := stalk_eq S x (p + 1) g ⟨insert j0 J.1, hv⟩
        rw [hg] at this
        rw [← this]; simp
    rw [h2, add_zero, extS_val] at this
    exact this
  · intro k hk
    have hv := valid_erase S x J k hk
    show extS S x (fun I => Hg j0 (extS S x g) I.1) (J.1.erase k) = _
    unfold extS
    rw [dif_pos hv]

theorem stalk_ker0_out (hx : x ∉ outsideAll S) : (germCoboundary S A x 0).ker = ⊥ := by
  obtain ⟨j0, hj0⟩ : ∃ j0, x ∈ S j0 := by
    by_contra h
    push Not at h
    exact hx h
  rw [eq_bot_iff]
  intro f hf
  rw [AddMonoidHom.mem_ker] at hf
  rw [AddSubgroup.mem_bot]
  funext I
  have hI : I.1 = ∅ := Finset.card_eq_zero.1 I.2.1
  have := DH j0 (extS S x f) ∅
  have h1 : Dg (Hg j0 (extS S x f)) ∅ = 0 := by unfold Dg; simp
  have h2 : Hg j0 (Dg (extS S x f)) ∅ = 0 := by
    unfold Hg
    rw [if_neg (Finset.notMem_empty _)]
    have hv : (insert j0 (∅ : Finset (Fin m))).card = 0 + 1 ∧ ∀ i ∈ insert j0 (∅ : Finset (Fin m)), x ∈ S i :=
      ⟨by simp, fun i hi => by simp at hi; rw [hi]; exact hj0⟩
    have := stalk_eq S x 0 f ⟨insert j0 ∅, hv⟩
    rw [hf] at this
    rw [← this]; simp
  rw [h1, h2, add_zero] at this
  show f I = 0
  rw [← extS_val S x f I, hI]
  exact this.symm

theorem stalk_in (hx : x ∈ outsideAll S) (p : ℕ) (g : GermCochain S A x (p + 1)) : g = 0 := by
  funext J
  exfalso
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [J.2.1]; omega : 0 < J.1.card)
  exact hx i (J.2.2 i hi)

theorem part1 : ∀ {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X),
      (x ∈ outsideAll S → (germCoboundary S A x 0).ker = ⊤) ∧
      (x ∉ outsideAll S → (germCoboundary S A x 0).ker = ⊥) ∧
      (∀ p : ℕ, (germCoboundary S A x (p + 1)).comp (germCoboundary S A x p) = 0) ∧
      (∀ p : ℕ, (germCoboundary S A x (p + 1)).ker = (germCoboundary S A x p).range) := by
  intro X m S A _ x
  refine ⟨?_, stalk_ker0_out S x, stalk_sq S x, ?_⟩
  · intro hx
    rw [eq_top_iff]
    intro f _
    rw [AddMonoidHom.mem_ker]
    exact stalk_in S x hx 0 _
  · intro p
    apply le_antisymm
    · by_cases hx : x ∈ outsideAll S
      · intro g _
        rw [stalk_in S x hx p g]
        exact AddSubgroup.zero_mem _
      · exact stalk_exact_out S x hx p
    · rintro _ ⟨f, rfl⟩
      rw [AddMonoidHom.mem_ker]
      have := congrArg (fun φ => φ f) (stalk_sq S x p)
      exact this

end stalk
end OMA.S_mo_48221.Pf
namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

section d2
variable (K : Bicomplex)

theorem d2_exists (α : SecondPage K 0 1) : ∃ β, TransgressesTo K α β := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective
    (s := (K.vert 0 0).range.comap (K.vert 0 1).ker.subtype)
    (α.1 : (K.vert 0 1).ker ⧸ ((K.vert 0 0).range.comap (K.vert 0 1).ker.subtype))
  have h2 : firstPageDiff K 0 1 α.1 = 0 := α.2
  rw [← hx] at h2
  have h3 : (QuotientAddGroup.mk (⟨K.horz 0 1 x.1, by rw [AddMonoidHom.mem_ker, K.vert_horz, x.2, map_zero]⟩ :
      (K.vert 1 1).ker) : (K.vert 1 1).ker ⧸ ((K.vert 1 0).range.comap (K.vert 1 1).ker.subtype)) = 0 := h2
  rw [QuotientAddGroup.eq_zero_iff] at h3
  obtain ⟨y, hy⟩ := h3
  exact ⟨_, x, y, hy, hx, rfl⟩

theorem d2_unique (α : SecondPage K 0 1) (β β' : SecondPage K 2 0) (h : TransgressesTo K α β) (h' : TransgressesTo K α β') :
    β = β' := by
  obtain ⟨x, y, hy, hx, rfl⟩ := h
  obtain ⟨x', y', hy', hx', rfl⟩ := h'
  have hxx : (QuotientAddGroup.mk x : (K.vert 0 1).ker ⧸ ((K.vert 0 0).range.comap (K.vert 0 1).ker.subtype)) =
      QuotientAddGroup.mk x' := hx.trans hx'.symm
  rw [QuotientAddGroup.eq] at hxx
  obtain ⟨w, hw⟩ := hxx
  have hw' : K.vert 0 0 w = -x.1 + x'.1 := hw
  apply QuotientAddGroup.eq.2
  refine ⟨⟨-y + y' - K.horz 0 0 w, ?_⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, map_add, map_neg, hy, hy', K.vert_horz, hw', map_add, map_neg]
    abel
  · apply Subtype.ext
    show K.horz 1 0 (-y + y' - K.horz 0 0 w) = -K.horz 1 0 y + K.horz 1 0 y'
    rw [map_sub, map_add, map_neg, K.horz_horz, sub_zero]

theorem d2_add (α α' : SecondPage K 0 1) (β β' : SecondPage K 2 0) (h : TransgressesTo K α β) (h' : TransgressesTo K α' β') :
    TransgressesTo K (α + α') (β + β') := by
  obtain ⟨x, y, hy, hx, rfl⟩ := h
  obtain ⟨x', y', hy', hx', rfl⟩ := h'
  refine ⟨x + x', y + y', ?_, ?_, ?_⟩
  · rw [map_add, hy, hy', ← map_add]; rfl
  · show (QuotientAddGroup.mk (x + x') : (K.vert 0 1).ker ⧸ ((K.vert 0 0).range.comap (K.vert 0 1).ker.subtype)) =
      α.1 + α'.1
    rw [QuotientAddGroup.mk_add, hx, hx']
    rfl
  · erw [← QuotientAddGroup.mk_add]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact (map_add _ _ _).symm

end d2
end OMA.S_mo_48221.Pf
namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

theorem part2 : ∀ K : Bicomplex, ∃! d2 : SecondPage K 0 1 →+ SecondPage K 2 0, ∀ α, TransgressesTo K α (d2 α) := by
  intro K
  let f : SecondPage K 0 1 → SecondPage K 2 0 := fun α => Classical.choose (d2_exists K α)
  have hf : ∀ α, TransgressesTo K α (f α) := fun α => Classical.choose_spec (d2_exists K α)
  refine ⟨AddMonoidHom.mk' f (fun a b => d2_unique K _ _ _ (hf (a + b)) (d2_add K a b _ _ (hf a) (hf b))),
    hf, ?_⟩
  intro g hg
  ext α
  exact d2_unique K α _ _ (hg α) (hf α)

theorem fin0_eq (a b : Fin 0 → ℤ) : a = b := funext (fun i => i.elim0)

theorem ss_quot {G : Type} [AddCommGroup G] [Subsingleton G] (N : AddSubgroup G) :
    Subsingleton (G ⧸ N) :=
  ⟨fun a b => by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b => rw [Subsingleton.elim a b]⟩

theorem ss21 : Subsingleton (SecondPage torusBicomplex 2 1) := by
  have : Subsingleton (torusBicomplex.grp 2 1) := ⟨fun a b => fin0_eq a b⟩
  have : Subsingleton (FirstPage torusBicomplex 2 1) := ss_quot (G := (torusBicomplex.vert 2 1).ker) _
  exact ss_quot (G := (firstPageDiff torusBicomplex 2 1).ker) _

theorem ss12 : Subsingleton (SecondPage torusBicomplex 1 2) := by
  have : Subsingleton (torusBicomplex.grp 1 2) := ⟨fun a b => fin0_eq a b⟩
  have : Subsingleton (FirstPage torusBicomplex 1 2) := ss_quot (G := (torusBicomplex.vert 1 2).ker) _
  exact ss_quot (G := (firstPageDiff torusBicomplex 1 2).ker) _

theorem ss22 : Subsingleton (SecondPage torusBicomplex 2 2) := by
  have : Subsingleton (torusBicomplex.grp 2 2) := ⟨fun a b => fin0_eq a b⟩
  have : Subsingleton (FirstPage torusBicomplex 2 2) := ss_quot (G := (torusBicomplex.vert 2 2).ker) _
  exact ss_quot (G := (firstPageDiff torusBicomplex 2 2).ker) _

theorem ss00 : Subsingleton (SecondPage torusBicomplex 0 0) := by
  have key : ∀ a : SecondPage torusBicomplex 0 0, a = 0 := by
    intro a
    have h2 : torusBicomplex.horz 0 0 a.1.1 = 0 := congrArg Subtype.val a.2
    have h3 : ((a.1.1 : Fin 4 → ℤ), (a.1.1 : Fin 4 → ℤ)) = ((0 : Fin 4 → ℤ), (0 : Fin 4 → ℤ)) := h2
    apply Subtype.ext; apply Subtype.ext
    exact congrArg Prod.fst h3
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem ss10 : Subsingleton (SecondPage torusBicomplex 1 0) := by
  have key : ∀ a : SecondPage torusBicomplex 1 0, a = 0 := by
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H z =>
    apply (QuotientAddGroup.eq_zero_iff _).2
    have hz1 : torCob10 (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0 := z.1.2
    have hz2 : torRes10 (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)) = 0 := congrArg Subtype.val z.2
    have e1 : ∀ i : Fin 4, (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 (i + 1) - (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 i = 0 :=
      fun i => congrFun (congrArg Prod.fst hz1) i
    have e2 : ∀ i : Fin 4, (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).2 i - (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1 i = 0 :=
      fun i => congrFun hz2 i
    refine ⟨⟨(z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1, ?_⟩, ?_⟩
    · show torCob00 _ = 0
      apply Prod.ext <;> funext i <;> exact e1 i
    · apply Subtype.ext
      show ((z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1, (z.1.1 : (Fin 4 → ℤ) × (Fin 4 → ℤ)).1) = z.1.1
      apply Prod.ext
      · rfl
      · funext i; exact (sub_eq_zero.1 (e2 i)).symm
  exact ⟨fun a b => by rw [key a, key b]⟩

end OMA.S_mo_48221.Pf
namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

abbrev P4 := (Fin 4 → ℤ) × (Fin 4 → ℤ)

theorem dv01_0 (c : P4) : torCob01 c 0 = c.1 1 - c.2 1 := rfl
theorem dv01_1 (c : P4) : torCob01 c 1 = c.2 3 - c.1 3 := rfl
theorem dv01_2 (c : P4) : torCob01 c 2 = c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0 := rfl
theorem dv01_3 (c : P4) : torCob01 c 3 = c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2 := rfl

theorem cocyc {c : P4} (h : torCob01 c = 0) :
    c.1 1 = c.2 1 ∧ c.2 3 = c.1 3 ∧ c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [dv01_0] at h0; rw [dv01_1] at h1; rw [dv01_2] at h2
  exact ⟨by simpa [sub_eq_zero] using h0, by simpa [sub_eq_zero] using h1, by simpa using h2⟩

theorem orient : ∀ c : (Fin 4 → ℤ) × (Fin 4 → ℤ), ∑ k : Fin 4, torCob01 c k = 0 := by
  intro c
  rw [Fin.sum_univ_four, dv01_0, dv01_1, dv01_2, dv01_3]
  ring

theorem delta_eqs {f : Fin 4 → ℤ} {u : Fin 4 → ℤ} (h : (fun i => f (i + 1) - f i) = u) :
    f 1 - f 0 = u 0 ∧ f 2 - f 1 = u 1 ∧ f 3 - f 2 = u 2 ∧ f 0 - f 3 = u 3 :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

theorem fun4_ext {u v : Fin 4 → ℤ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) :
    u = v := by
  funext i; fin_cases i <;> assumption

/-! ### SecondPage^{2,0} -/

def phi20pre : (firstPageDiff torusBicomplex 2 0).ker →+ (Fin 3 → ℤ) :=
  AddMonoidHom.mk' (fun g k => (g.1.1 : Fin 4 → ℤ) k.succ - (g.1.1 : Fin 4 → ℤ) 0)
    (by
      intro a b; funext k
      have hadd : ∀ i, ((a + b).1.1 : Fin 4 → ℤ) i = (a.1.1 : Fin 4 → ℤ) i + (b.1.1 : Fin 4 → ℤ) i :=
        fun i => rfl
      show ((a + b).1.1 : Fin 4 → ℤ) k.succ - ((a + b).1.1 : Fin 4 → ℤ) 0 = _
      rw [hadd, hadd]
      simp only [Pi.add_apply]; ring)

theorem const_of_ker10 (w : FirstPage torusBicomplex 1 0) :
    ∀ i, (w.1 : P4).1 i = (w.1 : P4).1 0 ∧ (w.1 : P4).2 i = (w.1 : P4).2 0 := by
  have hw : torCob10 (w.1 : P4) = 0 := w.2
  have e1 := delta_eqs (congrArg Prod.fst hw)
  have e2 := delta_eqs (congrArg Prod.snd hw)
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e1 e2
  intro i; fin_cases i <;> simp <;> constructor <;> linarith [e1.1, e1.2.1, e1.2.2.1, e2.1, e2.2.1, e2.2.2.1]

def phi20 : ((firstPageDiff torusBicomplex 2 0).ker ⧸ ((firstPageDiff torusBicomplex 1 0).range.comap (firstPageDiff torusBicomplex 2 0).ker.subtype)) →+ (Fin 3 → ℤ) :=
  QuotientAddGroup.lift _ phi20pre (by
    rintro g ⟨w, hw⟩
    have hg : torRes10 (w.1 : P4) = (g.1.1 : Fin 4 → ℤ) := congrArg Subtype.val hw
    have hc := const_of_ker10 w
    funext k
    show (g.1.1 : Fin 4 → ℤ) k.succ - (g.1.1 : Fin 4 → ℤ) 0 = 0
    rw [← hg]
    show ((w.1 : P4).2 - (w.1 : P4).1) k.succ - ((w.1 : P4).2 - (w.1 : P4).1) 0 = 0
    simp only [Pi.sub_apply]
    rw [(hc k.succ).1, (hc k.succ).2]; ring)

theorem phi20_bij : Function.Bijective phi20 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using QuotientAddGroup.induction_on with
    | H g =>
    apply (QuotientAddGroup.eq_zero_iff _).2
    have hk : ∀ k : Fin 3, (g.1.1 : Fin 4 → ℤ) k.succ - (g.1.1 : Fin 4 → ℤ) 0 = 0 :=
      fun k => congrFun ha k
    refine ⟨⟨((0 : Fin 4 → ℤ), fun _ => (g.1.1 : Fin 4 → ℤ) 0), ?_⟩, ?_⟩
    · show torCob10 _ = 0
      apply Prod.ext <;> funext i <;> simp [torCob10]
    · apply Subtype.ext
      have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
      funext i
      show (g.1.1 : Fin 4 → ℤ) 0 - 0 = (g.1.1 : Fin 4 → ℤ) i
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
      fin_cases i <;> simp
      · linarith
      · linarith
      · have : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
        rw [this] at h2; linarith
  · intro v
    refine ⟨QuotientAddGroup.mk ⟨⟨(![0, v 0, v 1, v 2] : Fin 4 → ℤ), rfl⟩, Subtype.ext (fin0_eq _ _)⟩, ?_⟩
    funext k
    show (![0, v 0, v 1, v 2] : Fin 4 → ℤ) k.succ - (![0, v 0, v 1, v 2] : Fin 4 → ℤ) 0 = v k
    fin_cases k <;> simp

end OMA.S_mo_48221.Pf
namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

/-! ### SecondPage^{0,1} -/

def psiPre : (torusBicomplex.vert 0 1).ker →+ ℤ :=
  AddMonoidHom.mk' (fun c => (c.1 : P4).2 0 - (c.1 : P4).1 0)
    (by
      intro a b
      have hadd : ((a + b).1 : P4) = ((a.1 : P4).1 + (b.1 : P4).1, (a.1 : P4).2 + (b.1 : P4).2) := rfl
      show ((a + b).1 : P4).2 0 - ((a + b).1 : P4).1 0 = _
      rw [hadd]
      simp only [Pi.add_apply]; ring)

def psi1 : ((torusBicomplex.vert 0 1).ker ⧸ ((torusBicomplex.vert 0 0).range.comap (torusBicomplex.vert 0 1).ker.subtype)) →+ ℤ :=
  QuotientAddGroup.lift _ psiPre (by
    rintro c ⟨f, hf⟩
    have hf' : torCob00 (f : Fin 4 → ℤ) = (c.1 : P4) := hf
    show (c.1 : P4).2 0 - (c.1 : P4).1 0 = 0
    rw [← hf']; simp [torCob00])

def psiE : SecondPage torusBicomplex 0 1 →+ ℤ := psi1.comp (firstPageDiff torusBicomplex 0 1).ker.subtype

theorem psiE_mk (x : (torusBicomplex.vert 0 1).ker) (h) :
    psiE ⟨QuotientAddGroup.mk x, h⟩ = (x.1 : P4).2 0 - (x.1 : P4).1 0 := rfl

theorem d1_01_zero (x : (torusBicomplex.vert 0 1).ker) (h : firstPageDiff torusBicomplex 0 1 (QuotientAddGroup.mk x) = 0) :
    ∃ y : P4, torCob10 y = (x.1 : P4) := by
  have h3 : (QuotientAddGroup.mk (⟨torusBicomplex.horz 0 1 x.1, by rw [AddMonoidHom.mem_ker, torusBicomplex.vert_horz, x.2, map_zero]⟩ :
      (torusBicomplex.vert 1 1).ker) : (torusBicomplex.vert 1 1).ker ⧸ ((torusBicomplex.vert 1 0).range.comap (torusBicomplex.vert 1 1).ker.subtype)) = 0 := h
  rw [QuotientAddGroup.eq_zero_iff] at h3
  obtain ⟨y, hy⟩ := h3
  exact ⟨y, hy⟩

theorem psiE_bij : Function.Bijective psiE := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, ha⟩ hz
    induction a using QuotientAddGroup.induction_on with
    | H x =>
    rw [psiE_mk] at hz
    apply Subtype.ext
    show (QuotientAddGroup.mk x : (torusBicomplex.vert 0 1).ker ⧸ ((torusBicomplex.vert 0 0).range.comap (torusBicomplex.vert 0 1).ker.subtype)) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    have hx : torCob01 (x.1 : P4) = 0 := x.2
    obtain ⟨c1, c2, c3⟩ := cocyc hx
    obtain ⟨y, hy⟩ := d1_01_zero x ha
    refine ⟨(y.1 : Fin 4 → ℤ), ?_⟩
    show torCob00 y.1 = (x.1 : P4)
    have e2 : (x.1 : P4).1 = (x.1 : P4).2 := by
      apply fun4_ext <;> linarith
    have hy1 : (fun i => y.1 (i + 1) - y.1 i) = (x.1 : P4).1 := congrArg Prod.fst hy
    apply Prod.ext
    · exact hy1
    · rw [← e2]; exact hy1
  · intro n
    have hc : torCob01 ((0 : Fin 4 → ℤ), (![n, 0, -n, 0] : Fin 4 → ℤ)) = 0 := by
      apply fun4_ext
      · rw [dv01_0]; simp
      · rw [dv01_1]; simp
      · rw [dv01_2]; simp
      · rw [dv01_3]; simp
    let x : (torusBicomplex.vert 0 1).ker := ⟨((0 : Fin 4 → ℤ), (![n, 0, -n, 0] : Fin 4 → ℤ)), hc⟩
    have hk : firstPageDiff torusBicomplex 0 1 (QuotientAddGroup.mk x) = 0 := by
      show (QuotientAddGroup.mk (⟨torusBicomplex.horz 0 1 x.1, by rw [AddMonoidHom.mem_ker, torusBicomplex.vert_horz, x.2, map_zero]⟩ :
        (torusBicomplex.vert 1 1).ker) : (torusBicomplex.vert 1 1).ker ⧸ ((torusBicomplex.vert 1 0).range.comap (torusBicomplex.vert 1 1).ker.subtype)) = 0
      apply (QuotientAddGroup.eq_zero_iff _).2
      refine ⟨(((0 : Fin 4 → ℤ), (![0, n, n, 0] : Fin 4 → ℤ)) : P4), ?_⟩
      show torCob10 _ = ((0 : Fin 4 → ℤ), (![n, 0, -n, 0] : Fin 4 → ℤ))
      apply Prod.ext
      · funext i; simp [torCob10]
      · apply fun4_ext <;> simp [torCob10]
    refine ⟨⟨QuotientAddGroup.mk x, hk⟩, ?_⟩
    show (x.1 : P4).2 0 - (x.1 : P4).1 0 = n
    simp [x]

end OMA.S_mo_48221.Pf
namespace OMA.S_mo_48221.Pf
open OMA.S_mo_48221

def s4 (v : Fin 4 → ℤ) : ℤ := v 0 + v 1 + v 2 + v 3

/-! ### SecondPage^{1,1} -/

def chiPre : (torusBicomplex.vert 1 1).ker →+ ℤ :=
  AddMonoidHom.mk' (fun c => s4 (c.1 : P4).2 - s4 (c.1 : P4).1)
    (by
      intro a b
      have hadd : ((a + b).1 : P4) = ((a.1 : P4).1 + (b.1 : P4).1, (a.1 : P4).2 + (b.1 : P4).2) := rfl
      show s4 ((a + b).1 : P4).2 - s4 ((a + b).1 : P4).1 = _
      rw [hadd]
      simp only [s4, Pi.add_apply]; ring)

def chi1 : ((torusBicomplex.vert 1 1).ker ⧸ ((torusBicomplex.vert 1 0).range.comap (torusBicomplex.vert 1 1).ker.subtype)) →+ ℤ :=
  QuotientAddGroup.lift _ chiPre (by
    rintro c ⟨y, hy⟩
    have hy' : torCob10 (y : P4) = (c.1 : P4) := hy
    show s4 (c.1 : P4).2 - s4 (c.1 : P4).1 = 0
    rw [← hy']; simp [torCob10, s4])

def chiE : ((firstPageDiff torusBicomplex 1 1).ker ⧸ ((firstPageDiff torusBicomplex 0 1).range.comap (firstPageDiff torusBicomplex 1 1).ker.subtype)) →+ ℤ :=
  QuotientAddGroup.lift _ (chi1.comp (firstPageDiff torusBicomplex 1 1).ker.subtype) (by
    rintro z ⟨β, hβ⟩
    induction β using QuotientAddGroup.induction_on with
    | H x =>
    have hz : (z.1 : FirstPage torusBicomplex 1 1) = QuotientAddGroup.mk (⟨torusBicomplex.horz 0 1 x.1, by
        rw [AddMonoidHom.mem_ker, torusBicomplex.vert_horz, x.2, map_zero]⟩ : (torusBicomplex.vert 1 1).ker) := hβ.symm
    show chi1 z.1 = 0
    rw [hz]
    show s4 (x.1 : P4).2 - s4 (x.1 : P4).1 = 0
    have hx : torCob01 (x.1 : P4) = 0 := x.2
    obtain ⟨c1, c2, c3⟩ := cocyc hx
    simp only [s4]; linarith)

def pre (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2]

theorem ss_E1_21 : Subsingleton (FirstPage torusBicomplex 2 1) := by
  have : Subsingleton (torusBicomplex.grp 2 1) := ⟨fun a b => fin0_eq a b⟩
  exact ss_quot (G := (torusBicomplex.vert 2 1).ker) _

theorem ss_E1_12 : Subsingleton (FirstPage torusBicomplex 1 2) := by
  have : Subsingleton (torusBicomplex.grp 1 2) := ⟨fun a b => fin0_eq a b⟩
  exact ss_quot (G := (torusBicomplex.vert 1 2).ker) _

theorem chiE_bij : Function.Bijective chiE := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using QuotientAddGroup.induction_on with
    | H z =>
    obtain ⟨a, haz⟩ := z
    induction a using QuotientAddGroup.induction_on with
    | H c =>
    have hch : s4 (c.1 : P4).2 - s4 (c.1 : P4).1 = 0 := ha
    apply (QuotientAddGroup.eq_zero_iff _).2
    set c' : P4 := c.1 with hc'def
    set s := s4 c'.1 with hs
    have hc' : torCob01 ((![s, 0, 0, 0] : Fin 4 → ℤ), (![s, 0, 0, 0] : Fin 4 → ℤ)) = 0 := by
      apply fun4_ext
      · rw [dv01_0]; simp
      · rw [dv01_1]; simp
      · rw [dv01_2]; simp
      · rw [dv01_3]; simp
    refine ⟨QuotientAddGroup.mk (⟨((![s, 0, 0, 0] : Fin 4 → ℤ), (![s, 0, 0, 0] : Fin 4 → ℤ)), hc'⟩ :
      (torusBicomplex.vert 0 1).ker), ?_⟩
    show (QuotientAddGroup.mk _ : (torusBicomplex.vert 1 1).ker ⧸ ((torusBicomplex.vert 1 0).range.comap (torusBicomplex.vert 1 1).ker.subtype)) =
      QuotientAddGroup.mk c
    apply QuotientAddGroup.eq.2
    refine ⟨((pre (c'.1 - ![s, 0, 0, 0]), pre (c'.2 - ![s, 0, 0, 0])) : P4), ?_⟩
    show torCob10 _ = ((-(![s, 0, 0, 0] : Fin 4 → ℤ) + c'.1, -(![s, 0, 0, 0] : Fin 4 → ℤ) + c'.2) : P4)
    simp only [s4] at hch hs
    apply Prod.ext
    · apply fun4_ext <;> simp [torCob10, pre] <;> ring_nf <;> linarith
    · apply fun4_ext <;> simp [torCob10, pre] <;> ring_nf <;> linarith
  · intro n
    have : Subsingleton (FirstPage torusBicomplex 2 1) := ss_E1_21
    let c : (torusBicomplex.vert 1 1).ker := ⟨((0 : Fin 4 → ℤ), (![n, 0, 0, 0] : Fin 4 → ℤ)), rfl⟩
    refine ⟨QuotientAddGroup.mk ⟨QuotientAddGroup.mk c, Subsingleton.elim _ _⟩, ?_⟩
    show s4 (c.1 : P4).2 - s4 (c.1 : P4).1 = n
    simp [c, s4]

/-! ### SecondPage^{0,2} -/

def sigPre : (torusBicomplex.vert 0 2).ker →+ ℤ :=
  AddMonoidHom.mk' (fun v => s4 (v.1 : Fin 4 → ℤ))
    (by
      intro a b
      have hadd : ∀ i, ((a + b).1 : Fin 4 → ℤ) i = (a.1 : Fin 4 → ℤ) i + (b.1 : Fin 4 → ℤ) i := fun i => rfl
      show s4 ((a + b).1 : Fin 4 → ℤ) = _
      simp only [s4, hadd]; ring)

def sig1 : ((torusBicomplex.vert 0 2).ker ⧸ ((torusBicomplex.vert 0 1).range.comap (torusBicomplex.vert 0 2).ker.subtype)) →+ ℤ :=
  QuotientAddGroup.lift _ sigPre (by
    rintro v ⟨c, hc⟩
    have hc' : torCob01 (c : P4) = (v.1 : Fin 4 → ℤ) := hc
    show s4 (v.1 : Fin 4 → ℤ) = 0
    rw [← hc']
    have := orient c
    rw [Fin.sum_univ_four] at this
    simpa [s4] using this)

def sigE : SecondPage torusBicomplex 0 2 →+ ℤ := sig1.comp (firstPageDiff torusBicomplex 0 2).ker.subtype

theorem sigE_bij : Function.Bijective sigE := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, ha⟩ hz
    induction a using QuotientAddGroup.induction_on with
    | H v =>
    have hv : s4 (v.1 : Fin 4 → ℤ) = 0 := hz
    apply Subtype.ext
    show (QuotientAddGroup.mk v : (torusBicomplex.vert 0 2).ker ⧸ ((torusBicomplex.vert 0 1).range.comap (torusBicomplex.vert 0 2).ker.subtype)) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    refine ⟨(((![(v.1 : Fin 4 → ℤ) 0 + (v.1 : Fin 4 → ℤ) 2, (v.1 : Fin 4 → ℤ) 0, 0, 0] : Fin 4 → ℤ),
      (![0, 0, 0, (v.1 : Fin 4 → ℤ) 1] : Fin 4 → ℤ)) : P4), ?_⟩
    show torCob01 _ = (v.1 : Fin 4 → ℤ)
    simp only [s4] at hv
    apply fun4_ext
    · rw [dv01_0]; simp
    · rw [dv01_1]; simp
    · rw [dv01_2]; simp
    · rw [dv01_3]; simp; linarith
  · intro n
    have : Subsingleton (FirstPage torusBicomplex 1 2) := ss_E1_12
    let v : (torusBicomplex.vert 0 2).ker := ⟨(![n, 0, 0, 0] : Fin 4 → ℤ), rfl⟩
    refine ⟨⟨QuotientAddGroup.mk v, Subsingleton.elim _ _⟩, ?_⟩
    show s4 (v.1 : Fin 4 → ℤ) = n
    simp [v, s4]

/-! ### d2 -/

theorem d2_rel (α : SecondPage torusBicomplex 0 1) (β : SecondPage torusBicomplex 2 0) (h : TransgressesTo torusBicomplex α β) :
    phi20 β = ![psiE α, psiE α, 0] := by
  obtain ⟨x, y, hy, hx, rfl⟩ := h
  have hpsi : psiE α = (x.1 : P4).2 0 - (x.1 : P4).1 0 := by
    show psi1 α.1 = _
    rw [← hx]; rfl
  rw [hpsi]
  have hy' : torCob10 (y : P4) = (x.1 : P4) := hy
  have e1 := delta_eqs (congrArg Prod.fst hy')
  have e2 := delta_eqs (congrArg Prod.snd hy')
  have hxc : torCob01 (x.1 : P4) = 0 := x.2
  obtain ⟨c1, c2, c3⟩ := cocyc hxc
  funext k
  show ((y : P4).2 - (y : P4).1) k.succ - ((y : P4).2 - (y : P4).1) 0 = _
  simp only [Pi.sub_apply]
  fin_cases k
  · simp; linarith
  · simp; linarith
  · simp
    show (y : P4).2 3 - (y : P4).1 3 - ((y : P4).2 0 - (y : P4).1 0) = 0
    linarith

theorem part3 : ((∀ c : (Fin 4 → ℤ) × (Fin 4 → ℤ), ∑ k : Fin 4, torCob01 c k = 0) ∧
      Subsingleton (SecondPage torusBicomplex 0 0) ∧
      Subsingleton (SecondPage torusBicomplex 1 0) ∧
      Nonempty (SecondPage torusBicomplex 2 0 ≃+ (Fin 3 → ℤ)) ∧
      Nonempty (SecondPage torusBicomplex 0 1 ≃+ ℤ) ∧
      Nonempty (SecondPage torusBicomplex 1 1 ≃+ ℤ) ∧
      Subsingleton (SecondPage torusBicomplex 2 1) ∧
      Nonempty (SecondPage torusBicomplex 0 2 ≃+ ℤ) ∧
      Subsingleton (SecondPage torusBicomplex 1 2) ∧
      Subsingleton (SecondPage torusBicomplex 2 2) ∧
      ∃ δ : SecondPage torusBicomplex 0 1 →+ SecondPage torusBicomplex 2 0,
        (∀ α, TransgressesTo torusBicomplex α (δ α)) ∧ Function.Injective δ ∧ δ ≠ 0 ∧
        ∃ (e₂₀ : SecondPage torusBicomplex 2 0 ≃+ (Fin 3 → ℤ))
          (e₀₁ : SecondPage torusBicomplex 0 1 ≃+ ℤ),
          ∀ α, e₂₀ (δ α) = ![e₀₁ α, e₀₁ α, 0]) := by
  refine ⟨orient, ss00, ss10, ⟨AddEquiv.ofBijective phi20 phi20_bij⟩,
    ⟨AddEquiv.ofBijective psiE psiE_bij⟩, ⟨AddEquiv.ofBijective chiE chiE_bij⟩, ss21,
    ⟨AddEquiv.ofBijective sigE sigE_bij⟩, ss12, ss22, ?_⟩
  obtain ⟨d2, hd2, _⟩ := part2 torusBicomplex
  refine ⟨d2, hd2, ?_, ?_, AddEquiv.ofBijective phi20 phi20_bij,
    AddEquiv.ofBijective psiE psiE_bij, fun α => d2_rel α (d2 α) (hd2 α)⟩
  · rw [injective_iff_map_eq_zero]
    intro α h0
    have := d2_rel α (d2 α) (hd2 α)
    have hz : phi20 (d2 α) = 0 := by rw [h0]; exact map_zero phi20
    rw [hz] at this
    have h1 : psiE α = 0 := by
      have := congrFun this 0
      simpa using this.symm
    exact psiE_bij.1 (h1.trans (map_zero psiE).symm)
  · obtain ⟨α, hα⟩ := psiE_bij.2 1
    intro h
    have := d2_rel α (d2 α) (hd2 α)
    have hz : phi20 (d2 α) = 0 := by rw [h]; exact map_zero phi20
    rw [hz, hα] at this
    have := congrFun this 0
    simp at this

end OMA.S_mo_48221.Pf

theorem OMA.solution : type_of% @OMA.S_mo_48221.main :=
  ⟨OMA.S_mo_48221.Pf.part1, OMA.S_mo_48221.Pf.part2, OMA.S_mo_48221.Pf.part3⟩
