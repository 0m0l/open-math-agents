import OMAStatements.S_mo_506874

open scoped DirectSum
open exteriorPower Module

namespace OMA.S_mo_506874
variable {R : Type*} [CommRing R]

private abbrev EA (R : Type*) [CommRing R] (n : ℕ) := ExteriorAlgebra R (Fin n → R)
private noncomputable def cx (n : ℕ) (x : Fin n) : EA R n →ₗ[R] EA R n :=
  CliffordAlgebra.contractLeft (LinearMap.proj x)
private noncomputable def CL (n : ℕ) : List (Fin n) → (EA R n →ₗ[R] EA R n)
  | [] => LinearMap.id
  | x :: L => CL n L ∘ₗ cx n x
private noncomputable def ev (n : ℕ) (t : Fin n) : EA R n :=
  ExteriorAlgebra.ι R (Pi.single t 1 : Fin n → R)
private noncomputable def eT (n : ℕ) (T : Finset (Fin n)) : EA R n :=
  (T.sort.map (ev (R := R) n)).prod

private lemma CL_append (n : ℕ) (x : Fin n) (L : List (Fin n)) (z : EA R n) :
    CL n (L ++ [x]) z = cx n x (CL n L z) := by
  induction L generalizing z with
  | nil => rfl
  | cons y L ih => exact ih _

private lemma cx_ev (n : ℕ) (x a : Fin n) (z : EA R n) :
    cx n x (ev n a * z) = ((Pi.single a (1 : R) : Fin n → R) x) • z - ev n a * cx n x z :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

private lemma cx_one (n : ℕ) (x : Fin n) : cx (R := R) n x 1 = 0 :=
  CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm R (Fin n → R))) _

private lemma ev_anti (n : ℕ) (a b : Fin n) : ev (R := R) n a * ev n b = -(ev n b * ev n a) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) ((Pi.single a 1 : Fin n → R) + Pi.single b 1)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma eT_ins_min (n : ℕ) (a : Fin n) (s : Finset (Fin n)) (h : ∀ x ∈ s, a < x) :
    eT (R := R) n (insert a s) = ev n a * eT n s := by
  unfold eT; rw [Finset.sort_insert (h₁ := fun b hb => (h b hb).le) (h₂ := fun h' => lt_irrefl _ (h a h'))]; simp

private lemma basis_coe (n k : ℕ) (T : Set.powersetCard (Fin n) k) :
    (((Pi.basisFun R (Fin n)).exteriorPower k T : ⋀[R]^k (Fin n → R)) : EA R n) = eT n T.1 := by
  rw [basis_apply]; unfold ιMulti_family
  simp only [Function.comp_def, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Pi.basisFun_apply, eT]
  congr 1; refine List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_ofFn, List.getElem_map, ev]; congr 2

private lemma cx_eT (n : ℕ) (x : Fin n) (T : Finset (Fin n)) :
    cx (R := R) n x (eT n T) = if x ∈ T then ((-1 : R) ^ (T.filter (· < x)).card) • eT n (T.erase x) else 0 := by
  induction T using Finset.induction_on_min with
  | empty => simp [eT, cx_one]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl _ (hs a h')
    rw [eT_ins_min n a s hs, cx_ev, ih]
    by_cases hxa : x = a
    · subst hxa
      simp [ha, Finset.filter_insert, Finset.filter_eq_empty_iff.mpr fun y hy => not_lt.mpr (hs y hy).le, Finset.erase_insert ha]
    · rw [Pi.single_eq_of_ne hxa, zero_smul, zero_sub]
      by_cases hx : x ∈ s
      · rw [if_pos hx, if_pos (Finset.mem_insert_of_mem hx), Finset.filter_insert, if_pos (hs x hx),
          Finset.card_insert_of_notMem (by simp [ha]), Finset.erase_insert_of_ne (Ne.symm hxa),
          eT_ins_min n a (s.erase x) (fun y hy => hs y (Finset.mem_of_mem_erase hy)),
          mul_smul_comm, pow_succ, mul_neg_one, neg_smul]
      · rw [if_neg hx, if_neg (by simp [hxa, hx]), mul_zero, neg_zero]

private lemma ev_mul_eT (n : ℕ) (x : Fin n) (T : Finset (Fin n)) :
    ev (R := R) n x * eT n T = if x ∈ T then 0 else ((-1 : R) ^ (T.filter (· < x)).card) • eT n (insert x T) := by
  induction T using Finset.induction_on_min with
  | empty => simp [eT, Finset.sort_singleton]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl _ (hs a h')
    rw [eT_ins_min n a s hs]
    rcases lt_trichotomy x a with hxa | rfl | hxa
    · have hmin : ∀ y ∈ insert a s, x < y := fun y hy => (Finset.mem_insert.mp hy).elim (· ▸ hxa) fun h => hxa.trans (hs y h)
      rw [if_neg fun h => lt_irrefl _ (hmin x h),
        Finset.filter_eq_empty_iff.mpr fun y hy => not_lt.mpr (hmin y hy).le,
        Finset.card_empty, pow_zero, one_smul, eT_ins_min n x (insert a s) hmin, eT_ins_min n a s hs]
    · rw [if_pos (Finset.mem_insert_self _ _), ← mul_assoc, ev, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [← mul_assoc, ev_anti, neg_mul, mul_assoc, ih]
      by_cases hx : x ∈ s
      · rw [if_pos hx, if_pos (Finset.mem_insert_of_mem hx), mul_zero, neg_zero]
      · rw [if_neg hx, if_neg (by simp [hxa.ne', hx]), Finset.filter_insert, if_pos hxa,
          Finset.card_insert_of_notMem (by simp [ha]), Finset.insert_comm,
          eT_ins_min n a (insert x s) fun y hy => (Finset.mem_insert.mp hy).elim (· ▸ hxa) (hs y),
          mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

private lemma CL_sort_eT (n : ℕ) (A T : Finset (Fin n)) :
    CL (R := R) n A.sort (eT n T) =
      if A ⊆ T then (∏ a ∈ A, (-1 : R) ^ ((T \ A).filter (· < a)).card) • eT n (T \ A) else 0 := by
  induction A using Finset.induction_on_min generalizing T with
  | empty => simp [CL]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h' => lt_irrefl _ (hs a h')
    rw [Finset.sort_insert (h₁ := fun b hb => (hs b hb).le) (h₂ := ha), CL, LinearMap.comp_apply, cx_eT]
    by_cases haT : a ∈ T
    · rw [if_pos haT, map_smul, ih]
      have hsub : s ⊆ T.erase a ↔ insert a s ⊆ T :=
        ⟨fun h => Finset.insert_subset haT (h.trans (Finset.erase_subset _ _)),
         fun h y hy => Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hy), h (Finset.mem_insert_of_mem hy)⟩⟩
      by_cases hs' : insert a s ⊆ T
      · have hfa : T.filter (· < a) = (T \ insert a s).filter (· < a) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun ⟨hy, hya⟩ => ⟨⟨hy, hya.ne, fun hys => lt_asymm hya (hs y hys)⟩, hya⟩, fun ⟨⟨hy, _, _⟩, hya⟩ => ⟨hy, hya⟩⟩
        rw [if_pos (hsub.mpr hs'), if_pos hs', show T.erase a \ s = T \ insert a s by ext; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
          smul_smul, Finset.prod_insert ha, hfa]
      · rw [if_neg fun h => hs' (hsub.mp h), if_neg hs', smul_zero]
    · rw [if_neg haT, if_neg fun h => haT (h (Finset.mem_insert_self _ _)), map_zero]

private lemma CL_sort_same (n : ℕ) (A T : Finset (Fin n)) (h : A.card = T.card) :
    CL (R := R) n A.sort (eT n T) = if A = T then 1 else 0 := by
  rw [CL_sort_eT]
  by_cases hAT : A ⊆ T
  · rcases Finset.eq_of_subset_of_card_le hAT h.ge with rfl; simp [eT]
  · rw [if_neg hAT, if_neg (fun e => hAT (by rw [e]))]

private lemma homog_ind {n d : ℕ} (P : EA R n → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) a, P a → P (r • a)) (hb : ∀ T : Finset (Fin n), T.card = d → P (eT n T))
    (z : EA R n) (hz : z ∈ ⋀[R]^d (Fin n → R)) : P z := by
  have hz' := congrArg (fun w : ⋀[R]^d (Fin n → R) => (w : EA R n)) (((Pi.basisFun R (Fin n)).exteriorPower d).sum_repr ⟨z, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, basis_coe] at hz'
  rw [← hz']; exact Finset.sum_induction _ P hadd h0 fun T _ => hsmul _ _ (hb T.1 (Set.powersetCard.mem_iff.mp T.2))

private lemma cx_mem (n d : ℕ) (x : Fin n) (z : EA R n) (hz : z ∈ ⋀[R]^d (Fin n → R)) :
    cx n x z ∈ ⋀[R]^(d - 1) (Fin n → R) ∧ (d = 0 → cx n x z = 0) :=
  homog_ind (fun z => cx n x z ∈ ⋀[R]^(d - 1) (Fin n → R) ∧ (d = 0 → cx n x z = 0)) (by simp)
    (fun _ _ ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨by rw [map_add]; exact add_mem a1 b1, fun h => by rw [map_add, a2 h, b2 h, add_zero]⟩)
    (fun _ _ ⟨a1, a2⟩ => ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ a1, fun h => by rw [map_smul, a2 h, smul_zero]⟩)
    (fun T hT => by
      rw [cx_eT]; split_ifs with hx
      · refine ⟨Submodule.smul_mem _ _ ?_, fun hd => by rw [hd, Finset.card_eq_zero] at hT; simp [hT] at hx⟩
        have hmem : eT (R := R) n (T.erase x) ∈ ⋀[R]^(T.erase x).card (Fin n → R) := by
          rw [← basis_coe n (T.erase x).card ⟨T.erase x, Set.powersetCard.mem_iff.mpr rfl⟩]; exact Submodule.coe_mem _
        rwa [Finset.card_erase_of_mem hx, hT] at hmem
      · exact ⟨Submodule.zero_mem _, fun _ => rfl⟩) z hz

private lemma CL_mem (n : ℕ) (L : List (Fin n)) : ∀ (d : ℕ) (z : EA R n), z ∈ ⋀[R]^d (Fin n → R) →
    CL n L z ∈ ⋀[R]^(d - L.length) (Fin n → R) ∧ (d < L.length → CL n L z = 0) := by
  induction L with
  | nil => intro d z hz; exact ⟨by simp only [List.length_nil, Nat.sub_zero]; exact hz, fun h => absurd h (Nat.not_lt_zero _)⟩
  | cons x L ih =>
    intro d z hz
    obtain ⟨h1, h2⟩ := cx_mem n d x z hz; obtain ⟨h3, h4⟩ := ih (d - 1) _ h1
    refine ⟨by rwa [show d - 1 - L.length = d - (x :: L).length by simp; omega] at h3, fun hd => ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | h; · rw [CL, LinearMap.comp_apply, h2 rfl, map_zero]
    · exact h4 (by simp at hd; omega)

private lemma cx_mul (n d : ℕ) (x : Fin n) (a b : EA R n) (ha : a ∈ ⋀[R]^d (Fin n → R)) :
    cx n x (a * b) = cx n x a * b + ((-1 : R) ^ d) • (a * cx n x b) := by
  have hlist : ∀ L : List (Fin n), cx n x ((L.map (ev n)).prod * b) =
      cx n x (L.map (ev n)).prod * b + ((-1 : R) ^ L.length) • ((L.map (ev n)).prod * cx n x b) := fun L => by
    induction L with
    | nil => simp [cx_one]
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [mul_assoc, cx_ev, ih, cx_ev]
      simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, pow_succ, mul_neg_one, neg_smul]; abel
  exact homog_ind (fun a => cx n x (a * b) = cx n x a * b + ((-1 : R) ^ d) • (a * cx n x b)) (by simp)
    (fun _ _ h h' => by simp only [add_mul, map_add, h, h', smul_add]; abel)
    (fun r _ h => by simp only [smul_mul_assoc, map_smul, h, smul_add]; rw [smul_comm r])
    (fun T hT => by have := hlist T.sort; rwa [Finset.length_sort, hT] at this) a ha

private lemma deg_one_comm (n d : ℕ) (y z : EA R n) (hy : y ∈ ⋀[R]^1 (Fin n → R)) (hz : z ∈ ⋀[R]^d (Fin n → R)) :
    y * z = ((-1 : R) ^ d) • (z * y) := by
  have hlist : ∀ (t : Fin n) (L : List (Fin n)), ev (R := R) n t * (L.map (ev n)).prod =
      ((-1 : R) ^ L.length) • ((L.map (ev n)).prod * ev n t) := fun t L => by
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [← mul_assoc, ev_anti, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]
  refine homog_ind (fun y => y * z = ((-1 : R) ^ d) • (z * y)) (by simp) (fun _ _ h h' => by rw [add_mul, mul_add, h, h', smul_add])
    (fun _ _ h => by rw [smul_mul_assoc, h, mul_smul_comm, smul_comm]) (fun T hT => ?_) y hy
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hT; simp only [eT, Finset.sort_singleton, List.map_singleton, List.prod_singleton]
  exact homog_ind (fun z => ev n t * z = ((-1 : R) ^ d) • (z * ev n t)) (by simp) (fun _ _ h h' => by rw [add_mul, mul_add, h, h', smul_add])
    (fun _ _ h => by rw [mul_smul_comm, h, smul_mul_assoc, smul_comm])
    (fun T' hT' => by have := hlist t T'.sort; rwa [Finset.length_sort, hT'] at this) z hz

private lemma B1 (n k : ℕ) (I J : Finset (Fin n)) (hI : I.card + 1 = k) (hJ : J.card = k + 1) (w w' : ⋀[R]^k (Fin n → R)) :
    CL n J.sort (CL n I.sort (w : EA R n) * (w' : EA R n)) =
      algebraMap R (EA R n) (∑ x ∈ J \ I,
        (-1 : R) ^ ((I.filter (· > x)).card + (J.filter (· < x)).card) *
          pluckerCoord n k w (insert x I) * pluckerCoord n k w' (J.erase x)) := by
  let pcL (S : Finset (Fin n)) : ⋀[R]^k (Fin n → R) →ₗ[R] R :=
    if h : S.card = k then ((Pi.basisFun R (Fin n)).exteriorPower k).coord ⟨S, Set.powersetCard.mem_iff.mpr h⟩ else 0
  have pcL_ap (S : Finset (Fin n)) (u : ⋀[R]^k (Fin n → R)) : pcL S u = pluckerCoord n k u S := by
    dsimp only [pcL]; unfold pluckerCoord; split_ifs <;> simp [Module.Basis.coord_apply]
  have pcL_b (S : Finset (Fin n)) (T : Set.powersetCard (Fin n) k) :
      pcL S ((Pi.basisFun R (Fin n)).exteriorPower k T) = if S = T.1 then 1 else 0 := by
    dsimp only [pcL]; by_cases h : S.card = k
    · rw [dif_pos h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h' : S = T.1
      · rw [if_pos (Subtype.ext h'.symm), if_pos h']
      · rw [if_neg fun e => h' (congrArg Subtype.val e).symm, if_neg h']
    · rw [dif_neg h, if_neg (fun e => h (by rw [e]; exact Set.powersetCard.mem_iff.mp T.2))]; rfl
  let F : ⋀[R]^k (Fin n → R) →ₗ[R] ⋀[R]^k (Fin n → R) →ₗ[R] EA R n :=
    ((LinearMap.mul R (EA R n)).compl₁₂ (CL n I.sort ∘ₗ (⋀[R]^k (Fin n → R)).subtype)
      (⋀[R]^k (Fin n → R)).subtype).compr₂ (CL n J.sort)
  let G : ⋀[R]^k (Fin n → R) →ₗ[R] ⋀[R]^k (Fin n → R) →ₗ[R] EA R n :=
    (∑ x ∈ J \ I, ((-1 : R) ^ ((I.filter (· > x)).card + (J.filter (· < x)).card)) •
      (LinearMap.mul R R).compl₁₂ (pcL (insert x I)) (pcL (J.erase x))).compr₂ (Algebra.linearMap R (EA R n))
  have hFG : F = G := LinearMap.ext_basis ((Pi.basisFun R (Fin n)).exteriorPower k) ((Pi.basisFun R (Fin n)).exteriorPower k) fun S T => by
    simp only [F, G, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
      Submodule.subtype_apply, basis_coe, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.linearMap_apply, smul_eq_mul, pcL_b]
    have hS := Set.powersetCard.mem_iff.mp S.2; have hT := Set.powersetCard.mem_iff.mp T.2
    by_cases hIS : I ⊆ S.1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (S.1 \ I).card = 1 by rw [Finset.card_sdiff_of_subset hIS]; omega)
      have hxS : x ∈ S.1 \ I := hx ▸ Finset.mem_singleton_self x
      have hxI : x ∉ I := (Finset.mem_sdiff.mp hxS).2
      have hSx : S.1 = insert x I := by
        ext y; simp only [Finset.mem_insert]
        exact ⟨fun hy => if hyI : y ∈ I then Or.inr hyI else Or.inl (by simpa [hx] using Finset.mem_sdiff.mpr ⟨hy, hyI⟩),
          fun h => h.elim (· ▸ (Finset.mem_sdiff.mp hxS).1) (hIS ·)⟩
      rw [hSx, CL_sort_eT, if_pos (Finset.subset_insert _ _),
        show insert x I \ I = {x} by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, h'⟩ => h.resolve_right h', fun h => ⟨Or.inl h, h ▸ hxI⟩⟩,
        show eT (R := R) n {x} = ev n x by simp [eT, Finset.sort_singleton],
        Finset.prod_pow_eq_pow_sum, show ∑ a ∈ I, (({x} : Finset (Fin n)).filter (· < a)).card = (I.filter (x < ·)).card by
          rw [Finset.card_filter]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.filter_singleton]; split_ifs <;> simp,
        smul_mul_assoc, ev_mul_eT]
      rw [Finset.sum_eq_single x (fun y hy hyx => by
        have hne : insert y I ≠ insert x I := fun e =>
          (Finset.mem_insert.mp (e ▸ Finset.mem_insert_self y I)).elim hyx (Finset.mem_sdiff.mp hy).2
        rw [if_neg hne]; ring)
        (fun hx' => by
          rw [Finset.erase_eq_of_notMem fun h => hx' (Finset.mem_sdiff.mpr ⟨h, hxI⟩), if_pos rfl,
            if_neg fun e => by rw [e] at hJ; omega]; ring)]
      rw [if_pos rfl, one_mul]
      by_cases hxT : x ∈ T.1
      · rw [if_pos hxT, smul_zero, map_zero, if_neg fun e => by rw [← e] at hxT; simp at hxT, mul_zero, map_zero]
      · rw [if_neg hxT, smul_smul, map_smul, CL_sort_same n J (insert x T.1) (by rw [Finset.card_insert_of_notMem hxT]; omega)]
        by_cases hJx : J = insert x T.1
        · subst hJx
          rw [Finset.erase_insert hxT, Finset.filter_insert, if_neg (lt_irrefl x)]
          simp only [↓reduceIte, mul_one]; rw [Algebra.algebraMap_eq_smul_one, pow_add]
        · rw [if_neg hJx, if_neg fun e => hJx (by
            have hxJ : x ∈ J := by by_contra h; rw [Finset.erase_eq_of_notMem h] at e; rw [e] at hJ; omega
            rw [← e, Finset.insert_erase hxJ]), smul_zero, mul_zero, map_zero]
    · rw [CL_sort_eT, if_neg hIS, zero_mul, map_zero,
        Finset.sum_eq_zero fun y _ => by rw [if_neg fun e => hIS (by rw [← e]; exact Finset.subset_insert y I)]; ring, map_zero]
  have := LinearMap.congr_fun (LinearMap.congr_fun hFG w) w'
  simp only [F, G, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.linearMap_apply, smul_eq_mul] at this
  rw [this]; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [pcL_ap, pcL_ap]; ring

private lemma gp_key (n k : ℕ) (w : ⋀[R]^k (Fin n → R)) (hw : SatisfiesGrassmannPlucker w)
    (S : Finset (Fin n)) (hS : S.card + 1 = k) : CL n S.sort (w : EA R n) * w = 0 := by
  have hz : CL n S.sort (w : EA R n) * w ∈ ⋀[R]^(k + 1) (Fin n → R) := by
    have h1 := (CL_mem n S.sort k _ w.2).1; rw [Finset.length_sort, show k - S.card = 1 by omega] at h1
    rw [add_comm]; exact SetLike.mul_mem_graded h1 w.2
  let z : ⋀[R]^(k + 1) (Fin n → R) := ⟨_, hz⟩
  have hF1 : ∀ T : Finset (Fin n), T.card = k + 1 → CL n T.sort (z : EA R n) = algebraMap R (EA R n) (pluckerCoord n (k + 1) z T) := fun T hT => by
    have hk : (CL n T.sort) ∘ₗ (⋀[R]^(k + 1) (Fin n → R)).subtype =
        (Algebra.linearMap R (EA R n)) ∘ₗ ((Pi.basisFun R (Fin n)).exteriorPower (k + 1)).coord ⟨T, Set.powersetCard.mem_iff.mpr hT⟩ :=
      ((Pi.basisFun R (Fin n)).exteriorPower (k + 1)).ext fun U => by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, basis_coe, Module.Basis.coord_apply,
          Module.Basis.repr_self, Algebra.linearMap_apply]
        rw [CL_sort_same n T U.1 (hT.trans (Set.powersetCard.mem_iff.mp U.2).symm), Finsupp.single_apply]
        by_cases h : T = U.1
        · rw [if_pos h, if_pos (Subtype.ext h.symm), map_one]
        · rw [if_neg h, if_neg fun e => h (congrArg Subtype.val e).symm, map_zero]
    simpa [pluckerCoord, hT, Module.Basis.coord_apply] using LinearMap.congr_fun hk z
  have hz0 : z = 0 := ((Pi.basisFun R (Fin n)).exteriorPower (k + 1)).repr.injective (by
    ext T; rw [map_zero, Finsupp.zero_apply]
    have hT := Set.powersetCard.mem_iff.mp T.2
    have h4 : algebraMap R (EA R n) (pluckerCoord n (k + 1) z T.1) = 0 := by
      rw [← hF1 T.1 hT, B1 n k S T.1 hS hT w w, hw S T.1 hS hT, map_zero]
    rw [ExteriorAlgebra.algebraMap_eq_zero_iff] at h4; simpa [pluckerCoord, hT] using h4)
  exact congrArg Subtype.val hz0

private def gen (n : ℕ) (u v : EA R n) (P : List (Fin n)) : Set (EA R n) :=
  {g | ∃ A B : List (Fin n), A.Sublist P ∧ B.Sublist P ∧ A.length + B.length = P.length ∧ g = CL n A u * CL n B v}

private lemma span_claim (n i : ℕ) (u v : EA R n) (hu : u ∈ ⋀[R]^i (Fin n → R)) (P : List (Fin n)) :
    CL n P (u * v) ∈ Submodule.span R (gen n u v P) := by
  induction P using List.reverseRecOn with
  | nil => exact Submodule.subset_span ⟨[], [], .slnil, .slnil, rfl, rfl⟩
  | append_singleton P x ih =>
    rw [CL_append]
    have hle : Submodule.span R (gen n u v P) ≤ (Submodule.span R (gen n u v (P ++ [x]))).comap (cx n x) := by
      rw [Submodule.span_le]
      rintro g ⟨A, B, hA, hB, hlen, rfl⟩
      show cx n x (CL n A u * CL n B v) ∈ Submodule.span R (gen n u v (P ++ [x]))
      rw [cx_mul n (i - A.length) x (CL n A u) (CL n B v) (CL_mem n A i u hu).1]
      exact add_mem (Submodule.subset_span ⟨A ++ [x], B, hA.append (.refl _), hB.trans (List.sublist_append_left _ _), by simp; omega, by rw [CL_append]⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, B ++ [x], hA.trans (List.sublist_append_left _ _), hB.append (.refl _), by simp; omega, by rw [CL_append]⟩))
    exact hle ih

lemma gp_join_closed : ∀ (n i j : ℕ) (u : ⋀[R]^i (Fin n → R)) (v : ⋀[R]^j (Fin n → R)),
    SatisfiesGrassmannPlucker u → SatisfiesGrassmannPlucker v → SatisfiesGrassmannPlucker (join u v) := by
  intro n i j u v hu hv I J hI hJ
  have deg0 : ∀ z : EA R n, z ∈ ⋀[R]^0 (Fin n → R) → ∃ r : R, algebraMap R (EA R n) r = z := fun z hz =>
    homog_ind (fun z => ∃ r : R, algebraMap R (EA R n) r = z) ⟨0, map_zero _⟩
      (fun _ _ ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r + s, by rw [map_add, hr, hs]⟩)
      (fun c _ ⟨r, hr⟩ => ⟨c * r, by rw [map_mul, Algebra.smul_def, hr]⟩)
      (fun T hT => by rcases Finset.card_eq_zero.mp hT with rfl; exact ⟨1, by rw [map_one]; simp [eT]⟩) z hz
  have hP := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort I)
  have hzero : CL n I.sort ((u : EA R n) * (v : EA R n)) * ((u : EA R n) * (v : EA R n)) = 0 := by
    refine Submodule.span_induction (p := fun g _ => g * ((u : EA R n) * (v : EA R n)) = 0) ?_
      (zero_mul _) (fun _ _ _ _ ha hb => by rw [add_mul, ha, hb, add_zero])
      (fun (r : R) _ _ ha => by rw [smul_mul_assoc r, ha, smul_zero]) (span_claim n i (u : EA R n) (v : EA R n) u.2 I.sort)
    · rintro g ⟨A, B, hA, hB, hAB, rfl⟩
      have hAlen : I.sort.length + 1 = i + j := by rw [Finset.length_sort]; omega
      have sA : A.toFinset.sort = A ∧ A.toFinset.card = A.length :=
        ⟨(List.toFinset_sort (r := (· ≤ ·)) (hl := (hP.sublist hA).imp ne_of_lt)).mpr ((hP.sublist hA).imp le_of_lt), List.toFinset_card_of_nodup ((hP.sublist hA).imp ne_of_lt)⟩
      have sB : B.toFinset.sort = B ∧ B.toFinset.card = B.length :=
        ⟨(List.toFinset_sort (r := (· ≤ ·)) (hl := (hP.sublist hB).imp ne_of_lt)).mpr ((hP.sublist hB).imp le_of_lt), List.toFinset_card_of_nodup ((hP.sublist hB).imp ne_of_lt)⟩
      obtain ⟨hAm, hA0⟩ := CL_mem n A i (u : EA R n) u.2; obtain ⟨hBm, hB0⟩ := CL_mem n B j (v : EA R n) v.2
      by_cases h1 : i < A.length; · rw [hA0 h1, zero_mul, zero_mul]
      by_cases h2 : A.length = i
      · obtain ⟨r, hr⟩ := deg0 _ (by rwa [show i - A.length = 0 by omega] at hAm)
        have hc := deg_one_comm n i _ (u : EA R n) (by rwa [show j - B.length = 1 by omega] at hBm) u.2
        have hVB := gp_key n j v hv B.toFinset (by rw [sB.2]; omega); rw [sB.1] at hVB
        rw [← hr, mul_assoc, ← mul_assoc (CL n B (v : EA R n)), hc, smul_mul_assoc, mul_assoc (u : EA R n), hVB]; simp
      by_cases h3 : A.length + 1 = i
      · obtain ⟨r, hr⟩ := deg0 _ (by rwa [show j - B.length = 0 by omega] at hBm)
        have hUA := gp_key n i u hu A.toFinset (by rw [sA.2]; omega); rw [sA.1] at hUA
        rw [← hr, ← Algebra.commutes, mul_assoc, ← mul_assoc (CL n A (u : EA R n)), hUA, zero_mul, mul_zero]
      · rw [hB0 (by omega), mul_zero, zero_mul]
  have h2 := B1 n (i + j) I J hI hJ (join u v) (join u v)
  have hjoin : (join u v : EA R n) = (u : EA R n) * (v : EA R n) := rfl
  rw [hjoin, hzero, map_zero] at h2
  exact (ExteriorAlgebra.algebraMap_eq_zero_iff _ _).mp h2.symm

end OMA.S_mo_506874

theorem OMA.solution : type_of% @OMA.S_mo_506874.main := by
  intro R _; exact OMA.S_mo_506874.gp_join_closed
