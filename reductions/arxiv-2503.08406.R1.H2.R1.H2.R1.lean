import OMAReductions.R_arxiv_2503_08406_R1_H2_R1

/-!
# Exact-surplus reduction for 2-resilient triple systems

Minimal maximum-matching witnesses for two-vertex deletions satisfy
the two-element Bollobás set-pairs bound. The proof uses symmetric
products of coefficients of polynomials vanishing on the matching
supports. Their union is itself 2-resilient and has no more edges than
the conjectured bound. It spans the full support of the original
family. Counting outside one maximum matching bounds the support by
twice the conjectured edge count plus s. A surplus family can then be
trimmed to exactly one excess edge and relabeled on this bounded order.

Credit: @pRizz.
-/

namespace OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1

/-! The two-element set-pairs bound via symmetric polynomial coefficients. -/

open Finset Polynomial

namespace ResilientSurplus

theorem pair_bound {I : Type*} [Fintype I] [DecidableEq I] {n r : ℕ}
    (A : I → Finset (Fin n)) (x y : I → Fin n) (hcard : ∀ i, (A i).card = r)
    (hown : ∀ i, x i ∉ A i ∧ y i ∉ A i)
    (hcross : ∀ i j, i ≠ j → x j ∈ A i ∨ y j ∈ A i) :
    Fintype.card I ≤ (r+2).choose 2 := by
  classical
  let cast : Fin n → ℚ := fun v => (v.val : ℚ)
  have hcast : Function.Injective cast :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  let P : I → ℚ[X] := fun i => ∏ a ∈ A i, (X - C (cast a))
  have hd (i : I) : (P i).natDegree < r+1 := by
    have h := natDegree_prod_le (A i) (fun a => (X : ℚ[X]) - C (cast a))
    simpa only [P, natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, hcard] using
      (h.trans_lt (show ((∑ a ∈ A i, ((X : ℚ[X]) - C (cast a)).natDegree)) < r+1 by
        simp [hcard]))
  have heval (i : I) (z : ℚ) :
      (P i).eval z = ∑ k : Fin (r+1), (P i).coeff k.val * z^k.val := by
    calc
      _ = ∑ k ∈ range (r+1), (P i).coeff k * z^k := eval_eq_sum_range' (hd i) z
      _ = _ := (Fin.sum_univ_eq_sum_range (fun k : ℕ => (P i).coeff k * z^k) (r+1)).symm
  have hzero (i : I) (v : Fin n) : (P i).eval (cast v) = 0 ↔ v ∈ A i := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨w,hw,he⟩ => hcast he ▸ hw,fun hv => ⟨v,hv,rfl⟩⟩
  let Q : I → (Sym2 (Fin (r+1)) → ℚ) := fun i =>
    Sym2.lift ⟨fun k l => (P i).coeff k.val * (P i).coeff l.val,
      fun _ _ => mul_comm _ _⟩
  let L : I → (Sym2 (Fin (r+1)) → ℚ) →ₗ[ℚ] ℚ := fun j =>
    { toFun := fun q => ∑ k : Fin (r+1), ∑ l : Fin (r+1),
        q s(k,l) * (cast (x j))^k.val * (cast (y j))^l.val
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro c q
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, RingHom.id_apply] }
  have hvalue (i j : I) : L j (Q i) = (P i).eval (cast (x j)) * (P i).eval (cast (y j)) := by
    rw [heval, heval, Finset.sum_mul_sum]
    change (∑ k : Fin (r+1), ∑ l : Fin (r+1),
      Q i s(k,l) * (cast (x j))^k.val * (cast (y j))^l.val) = _
    simp only [Q, Sym2.lift_mk]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  have hz (i j : I) (hn : i ≠ j) : L j (Q i) = 0 := by
    rw [hvalue]
    rcases hcross i j hn with hx | hy
    · rw [(hzero i _).2 hx, zero_mul]
    · rw [(hzero i _).2 hy, mul_zero]
  have hnon (i : I) : L i (Q i) ≠ 0 := by
    rw [hvalue]
    exact mul_ne_zero ((hzero i _).not.mpr (hown i).1) ((hzero i _).not.mpr (hown i).2)
  have hind : LinearIndependent ℚ Q := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw j
    have hq : ∑ i, w i * L j (Q i) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (L j) hw
    rw [sum_eq_single j] at hq
    · exact (mul_eq_zero.mp hq).resolve_right (hnon j)
    · intro i _ hij
      rw [hz i j hij, mul_zero]
    · simp
  simpa only [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin,
    Nat.add_assoc, Nat.reduceAdd] using hind.fintype_card_le_finrank

end ResilientSurplus

/-! A bounded hereditary certificate for two-vertex resilience. -/

open Finset OMA.S_arxiv_2503_08406

namespace ResilientSurplus

private theorem choose_identity (s : ℕ) :
    (3*s+2).choose 3 = (3*s+2).choose 2 * s := by
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0<3)
  have hh := Nat.choose_succ_right_eq (3*s+2) 2
  rw [show 3*s+2-2 = 3*s by omega] at hh
  calc
    _ = (3*s+2).choose 2 * (3*s) := hh
    _ = _ := by ring

theorem small_certificate {n s : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hr : IsResilient F s) :
    ∃ W ⊆ F, W.card ≤ (3*s+2).choose 3 ∧ HasMatchingNumber W s ∧ IsResilient W s := by
  classical
  let R := F.powerset.filter (fun M => IsMatching F M ∧ M.card = s)
  let support : Finset (Finset (Fin n)) → Finset (Fin n) := fun M => M.biUnion id
  let good : Finset (Finset (Finset (Fin n))) → Prop :=
    fun C => ∀ D : Finset (Fin n), D.card = 2 → ∃ M ∈ C, Disjoint (support M) D
  have hR : good R := by
    intro D hD
    obtain ⟨M,hM,hMC,havoid⟩ := hr D hD.le
    refine ⟨M, mem_filter.mpr ⟨mem_powerset.mpr hM.1,hM,hMC⟩,disjoint_left.mpr ?_⟩
    intro x hx hdx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (havoid e he) hxe hdx
  have hex : ∃ k, ∃ C : Finset (Finset (Finset (Fin n))), C.card = k ∧ C ⊆ R ∧ good C :=
    ⟨R.card,R,rfl,subset_rfl,hR⟩
  obtain ⟨C,hCC,hCR,hC⟩ := Nat.find_spec hex
  have hprivate (M : {m // m ∈ C}) : ∃ D : Finset (Fin n), D.card = 2 ∧
      Disjoint (support M.val) D ∧
      ∀ J ∈ C, J ≠ M.val → ¬ Disjoint (support J) D := by
    have hbad : ¬ good (C.erase M.val) := by
      intro hg
      have he := Nat.find_min' hex
        ⟨C.erase M.val,rfl,(erase_subset _ _).trans hCR,hg⟩
      rw [← hCC] at he
      exact (card_erase_lt_of_mem M.property).not_ge he
    change ¬ (∀ D : Finset (Fin n), D.card = 2 →
      ∃ J ∈ C.erase M.val, Disjoint (support J) D) at hbad
    push Not at hbad
    obtain ⟨D,hD,hDall⟩ := hbad
    obtain ⟨J,hJC,hJD⟩ := hC D hD
    have heq : J = M.val := by
      by_contra hne
      exact hDall J (mem_erase.mpr ⟨hne,hJC⟩) hJD
    refine ⟨D,hD,heq ▸ hJD,?_⟩
    intro J' hJ hne
    exact hDall J' (mem_erase.mpr ⟨hne,hJ⟩)
  have hcert (M : Finset (Finset (Fin n))) (hM : M ∈ C) :
      IsMatching F M ∧ M.card = s := (mem_filter.mp (hCR hM)).2
  have hsupport (i : {m // m ∈ C}) : (support i.val).card = 3*s := by
    obtain ⟨hM,hMs⟩ := hcert i.val i.property
    have hd : (↑i.val : Set (Finset (Fin n))).PairwiseDisjoint id :=
      fun e he f hf hne => hM.2 e he f hf hne
    change (i.val.biUnion id).card = _
    rw [card_biUnion hd]
    calc
      _ = ∑ _e ∈ i.val, 3 := sum_congr rfl (fun e he => h3 e (hM.1 he))
      _ = _ := by simp [hMs,mul_comm]
  classical
  have hxy (j : {m // m ∈ C}) : ∃ x y : Fin n,
      x ∉ support j.val ∧ y ∉ support j.val ∧
      ∀ i : {m // m ∈ C}, i ≠ j → x ∈ support i.val ∨ y ∈ support i.val := by
    obtain ⟨D,hD,hDj,hDall⟩ := hprivate j
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hD
    refine ⟨x,y,?_,?_,?_⟩
    · exact fun hx => disjoint_left.mp hDj hx (by simp)
    · exact fun hy => disjoint_left.mp hDj hy (by simp)
    · intro i hij
      have he : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      obtain ⟨z,hz,hzy⟩ := not_disjoint_iff.mp (hDall i.val i.property he)
      simp only [mem_insert, mem_singleton] at hzy
      exact hzy.elim (fun h => Or.inl (h ▸ hz)) (fun h => Or.inr (h ▸ hz))
  choose x y hxo hyo hcross using hxy
  have hcount : C.card ≤ (3*s+2).choose 2 := by
    simpa only [Fintype.card_coe] using pair_bound
      (fun i : {m // m ∈ C} => support i.val) x y hsupport
      (fun i => ⟨hxo i,hyo i⟩) (fun i j h => hcross j i h)
  let W := C.biUnion id
  have hWF : W ⊆ F := by
    intro e he
    obtain ⟨M,hM,heM⟩ := mem_biUnion.mp he
    exact (hcert M hM).1.1 heM
  have hWbound : W.card ≤ (3*s+2).choose 3 := calc
    W.card ≤ ∑ M ∈ C, (id M).card := card_biUnion_le
    _ = C.card*s := by
      simp only [id_eq]
      rw [sum_congr rfl (fun M hM => (hcert M hM).2),sum_const,smul_eq_mul]
    _ ≤ (3*s+2).choose 2*s := Nat.mul_le_mul_right _ hcount
    _ = (3*s+2).choose 3 := (choose_identity s).symm
  have hWr : IsResilient W s := by
    intro D hD
    have hu : 2 ≤ (univ : Finset (Fin n)).card := by simpa using hn
    obtain ⟨D',hDD',_,hD'⟩ := exists_subsuperset_card_eq (subset_univ D) hD hu
    obtain ⟨M,hM,havoid⟩ := hC D' hD'
    obtain ⟨hMF,hMs⟩ := hcert M hM
    refine ⟨M,⟨fun e he => mem_biUnion.mpr ⟨M,hM,he⟩,hMF.2⟩,hMs,?_⟩
    intro e he
    exact disjoint_left.mpr fun z hz hDz =>
      disjoint_left.mp havoid (mem_biUnion.mpr ⟨e,he,hz⟩) (hDD' hDz)
  refine ⟨W,hWF,hWbound,⟨?_,?_⟩,hWr⟩
  · obtain ⟨M,hM,hMs,_⟩ := hWr ∅ (by simp)
    exact ⟨M,hM,hMs⟩
  · intro m ⟨M,hM,hMs⟩
    exact hm.2 ⟨M,⟨hM.1.trans hWF,hM.2⟩,hMs⟩

theorem hit_max_support {n s : ℕ} {F M : Finset (Finset (Fin n))}
    (hm : HasMatchingNumber F s) (hM : IsMatching F M) (hMs : M.card = s)
    {e : Finset (Fin n)} (he : e ∈ F) (hne : e.Nonempty) :
    ¬ Disjoint e (M.biUnion id) := by
  classical
  intro hB
  have hdis (f : Finset (Fin n)) (hf : f ∈ M) : Disjoint e f := by
    apply disjoint_left.mpr
    intro x hxe hxf
    exact disjoint_left.mp hB hxe (mem_biUnion.mpr ⟨f,hf,hxf⟩)
  obtain ⟨x,hx⟩ := hne
  have heM : e ∉ M := fun he' => disjoint_left.mp (hdis e he') hx hx
  have hNew : IsMatching F (insert e M) := by
    refine ⟨insert_subset_iff.mpr ⟨he,hM.1⟩,?_⟩
    intro u hu v hv hne
    rcases mem_insert.mp hu with hEq | hMu
    · subst u
      rcases mem_insert.mp hv with hEq | hMv
      · exact (hne hEq.symm).elim
      · exact hdis v hMv
    · rcases mem_insert.mp hv with hEq | hMv
      · subst v
        exact (hdis u hMu).symm
      · exact hM.2 u hMu v hMv hne
  have hbound := hm.2 ⟨insert e M,hNew,rfl⟩
  rw [card_insert_of_notMem heM,hMs] at hbound
  omega

theorem same_support {n s : ℕ} {F W : Finset (Finset (Fin n))}
    (h3 : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hWF : W ⊆ F) (hwr : IsResilient W s) :
    F.biUnion id = W.biUnion id := by
  classical
  apply Subset.antisymm _ (biUnion_subset_biUnion_of_subset_left _ hWF)
  intro x hx
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
  change x ∈ e at hxe
  by_contra hbad
  let D := e ∩ W.biUnion id
  have hDsub : D ⊆ e.erase x := by
    intro z hz
    obtain ⟨he',hw⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨(fun h => hbad (h ▸ hw)),he'⟩
  have hD := card_le_card hDsub
  rw [card_erase_of_mem hxe,h3 e he] at hD
  obtain ⟨M,hM,hMs,hMd⟩ := hwr D hD
  apply hit_max_support hm ⟨hM.1.trans hWF,hM.2⟩ hMs he ⟨x,hxe⟩
  apply disjoint_left.mpr
  intro z hz hzM
  obtain ⟨f,hf,hzf⟩ := mem_biUnion.mp hzM
  have hzw : z ∈ W.biUnion id := mem_biUnion.mpr ⟨f,hM.1 hf,hzf⟩
  exact disjoint_left.mp (hMd f hf) hzf (mem_inter.mpr ⟨hz,hzw⟩)

theorem minimal_resilient_card_le {n s : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hr : IsResilient F s)
    (hminimal : ∀ W ⊂ F, ¬ IsResilient W s) :
    F.card ≤ (3*s+2).choose 3 := by
  obtain ⟨W,hW,hcard,_,hWr⟩ := small_certificate hn F h3 hm hr
  have hEq : W = F := by
    by_contra hne
    exact (hminimal W (Finset.ssubset_iff_subset_ne.mpr ⟨hW,hne⟩)) hWr
  exact hEq ▸ hcard

theorem exact_surplus {n s : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hr : IsResilient F s)
    (hlarge : (3*s+2).choose 3 < F.card) :
    ∃ G ⊆ F, G.card = (3*s+2).choose 3+1 ∧ HasMatchingNumber G s ∧ IsResilient G s := by
  obtain ⟨W,hW,hc,hWm,hWr⟩ := small_certificate hn F h3 hm hr
  obtain ⟨G,hWG,hGF,hGc⟩ := exists_subsuperset_card_eq hW (by omega) hlarge
  have hres : IsResilient G s := by
    intro D hD
    obtain ⟨M,hM,hMC,hMd⟩ := hWr D hD
    exact ⟨M,⟨hM.1.trans hWG,hM.2⟩,hMC,hMd⟩
  refine ⟨G,hGF,hGc,⟨?_,?_⟩,hres⟩
  · obtain ⟨M,hM,hMs,_⟩ := hres ∅ (by simp)
    exact ⟨M,hM,hMs⟩
  · intro m ⟨M,hM,hMs⟩
    exact hm.2 ⟨M,⟨hM.1.trans hGF,hM.2⟩,hMs⟩

end ResilientSurplus

/-! Preserve uniformity, matching number and resilience under support relabeling. -/

open Finset OMA.S_arxiv_2503_08406

namespace ResilientSurplus

theorem reindex {n m s : ℕ} (F : Finset (Finset (Fin n))) (f : Fin n → Fin m)
    (hinj : Set.InjOn f (F.biUnion id : Set (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3) (hM : HasMatchingNumber F s) (hR : IsResilient F s) :
    ∃ G : Finset (Finset (Fin m)), G.card = F.card ∧ (∀ e ∈ G, e.card = 3) ∧
      HasMatchingNumber G s ∧ IsResilient G s := by
  classical
  let U := F.biUnion id
  let fe : Finset (Fin n) → Finset (Fin m) := Finset.image f
  let G := F.image fe
  have hactive (e : Finset (Fin n)) (he : e ∈ F) (x : Fin n) (hx : x ∈ e) : x ∈ U :=
    mem_biUnion.mpr ⟨e,he,hx⟩
  have hmono {e d : Finset (Fin n)} (he : e ∈ F) (hd : d ∈ F)
      (hsub : fe e ⊆ fe d) : e ⊆ d := by
    intro x hx
    obtain ⟨y,hy,hEq⟩ := mem_image.mp (hsub (mem_image.mpr ⟨x,hx,rfl⟩))
    exact (hinj (hactive d hd y hy) (hactive e he x hx) hEq) ▸ hy
  have hinjE : Set.InjOn fe (F : Set (Finset (Fin n))) := by
    intro e he d hd heq
    exact Subset.antisymm (hmono he hd heq.le) (hmono hd he heq.ge)
  have hcardE (e : Finset (Fin n)) (he : e ∈ F) : (fe e).card = e.card :=
    card_image_of_injOn (hinj.mono (fun x hx => hactive e he x hx))
  have hcardM {M : Finset (Finset (Fin n))} (hMF : M ⊆ F) : (M.image fe).card = M.card :=
    card_image_of_injOn (hinjE.mono hMF)
  have pushM {M : Finset (Finset (Fin n))} (h : IsMatching F M) :
      IsMatching G (M.image fe) := by
    refine ⟨image_mono fe h.1,?_⟩
    intro a ha b hb hab
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    have hne : e ≠ d := fun h => hab (congrArg fe h)
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,heq⟩ := mem_image.mp hz
    obtain ⟨y,hy,heq'⟩ := mem_image.mp hz'
    have hexy := hinj (hactive e (h.1 he) x hx) (hactive d (h.1 hd) y hy) (heq.trans heq'.symm)
    exact disjoint_left.mp (h.2 e he d hd hne) (hexy ▸ hx) hy
  have pullM {M : Finset (Finset (Fin m))} (h : IsMatching G M) :
      ∃ J, IsMatching F J ∧ (J.image fe) = M := by
    let J := F.filter (fun e => fe e ∈ M)
    have hEq : J.image fe = M := by
      ext d
      constructor
      · intro hd
        obtain ⟨e,he,rfl⟩ := mem_image.mp hd
        exact (mem_filter.mp he).2
      · intro hd
        obtain ⟨e,he,rfl⟩ := mem_image.mp (h.1 hd)
        exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hd⟩,rfl⟩
    refine ⟨J,⟨filter_subset _ _,?_⟩,hEq⟩
    intro a ha b hb hn
    obtain ⟨haF,haG⟩ := mem_filter.mp ha
    obtain ⟨hbF,hbG⟩ := mem_filter.mp hb
    have hne : fe a ≠ fe b := fun h => hn (hinjE haF hbF h)
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp (h.2 _ haG _ hbG hne)
      (mem_image.mpr ⟨x,hx,rfl⟩) (mem_image.mpr ⟨x,hy,rfl⟩)
  have hres : IsResilient G s := by
    intro B hB
    let D := U.filter fun x => f x ∈ B
    have hsub : D.image f ⊆ B := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    have hD := card_le_card hsub
    rw [card_image_of_injOn (hinj.mono (filter_subset _ _))] at hD
    obtain ⟨M,hM,hMC,hMd⟩ := hR D (hD.trans hB)
    refine ⟨M.image fe,pushM hM,by rw [hcardM hM.1,hMC],?_⟩
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    apply disjoint_left.mpr
    intro y hy hBy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact disjoint_left.mp (hMd a ha) hx (mem_filter.mpr ⟨hactive a (hM.1 ha) x hx,hBy⟩)
  refine ⟨G,card_image_of_injOn hinjE,?_,⟨?_,?_⟩,hres⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    rw [hcardE a ha,h3 a ha]
  · obtain ⟨M,hM,hMC,_⟩ := hres ∅ (by simp)
    exact ⟨M,hM,hMC⟩
  · intro k ⟨M,hM',hc⟩
    obtain ⟨J,hJ,hEq⟩ := pullM hM'
    have hJC := hcardM hJ.1
    rw [hEq,hc] at hJC
    exact hM.2 ⟨J,hJ,hJC.symm⟩

theorem support_bound {n s : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3) (hm : HasMatchingNumber F s) (hr : IsResilient F s) :
    (F.biUnion id).card ≤ 2*((3*s+2).choose 3)+s := by
  classical
  obtain ⟨W,hW,hWc,hWm,hWr⟩ := small_certificate hn F h3 hm hr
  obtain ⟨M,hM,hMs⟩ := hWm.1
  let B := M.biUnion id
  have hB : B.card = 3*s := by
    have hd : (↑M : Set (Finset (Fin n))).PairwiseDisjoint id :=
      fun e he f hf hne => hM.2 e he f hf hne
    change (M.biUnion id).card = _
    rw [card_biUnion hd]
    calc
      _ = ∑ _e ∈ M, 3 := sum_congr rfl (fun e he => h3 e (hW (hM.1 he)))
      _ = _ := by simp [hMs,mul_comm]
  have hc (e : Finset (Fin n)) (he : e ∈ W \ M) : (e \ B).card ≤ 2 := by
    have heW := (mem_sdiff.mp he).1
    have hne : e.Nonempty := card_pos.mp (by rw [h3 e (hW heW)]; decide)
    obtain ⟨x,hxe,hxB⟩ := not_disjoint_iff.mp (hit_max_support hWm hM hMs heW hne)
    have hsub : e \ B ⊆ e.erase x := by
      intro y hy
      obtain ⟨hye,hyB⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨(fun heq => hyB (heq.symm ▸ hxB)),hye⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem hxe,h3 e (hW heW)] at hh
    exact hh
  have hs : W.biUnion id ⊆ B ∪ (W \ M).biUnion (· \ B) := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact mem_union_left _ hzB
    · obtain ⟨e,he,hez⟩ := mem_biUnion.mp hz
      have hnot : e ∉ M := fun hem => hzB (mem_biUnion.mpr ⟨e,hem,hez⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨he,hnot⟩,
        mem_sdiff.mpr ⟨hez,hzB⟩⟩)
  have hsW : s ≤ W.card := hMs ▸ card_le_card hM.1
  rw [same_support h3 hm hW hWr]
  calc
    _ ≤ (B ∪ (W \ M).biUnion (· \ B)).card := card_le_card hs
    _ ≤ B.card + ((W \ M).biUnion (· \ B)).card := card_union_le _ _
    _ ≤ B.card + ∑ e ∈ W \ M, (e \ B).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ B.card + ∑ _e ∈ W \ M, 2 := Nat.add_le_add_left (sum_le_sum hc) _
    _ = 2*W.card+s := by
      rw [sum_const,smul_eq_mul,card_sdiff_of_subset hM.1,hMs,hB]
      omega
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hWc) _

theorem compress {n s m : ℕ} (hn : 2 ≤ n) (hm0 : 0 < m)
    (hcap : 2*((3*s+2).choose 3)+s ≤ m) (F : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ F, e.card = 3) (hm : HasMatchingNumber F s) (hr : IsResilient F s) :
    ∃ G : Finset (Finset (Fin m)), G.card = F.card ∧ (∀ e ∈ G, e.card = 3) ∧
      HasMatchingNumber G s ∧ IsResilient G s := by
  classical
  let U := F.biUnion id
  have hu : Fintype.card (↥U) ≤ m := by
    rw [Fintype.card_coe]
    exact (support_bound hn F h3 hm hr).trans hcap
  let e := Fintype.equivFin (↥U)
  let g := Fin.castLEEmb hu
  let f (v : Fin n) : Fin m := if hv : v ∈ U then g (e ⟨v,hv⟩) else ⟨0,hm0⟩
  have hf : Set.InjOn f (F.biUnion id : Set (Fin n)) := by
    intro v hv w hw he
    have hv' : v ∈ U := hv
    have hw' : w ∈ U := hw
    change f v = f w at he
    dsimp only [f] at he
    rw [dif_pos hv',dif_pos hw'] at he
    exact congrArg Subtype.val (e.injective (g.injective he))
  exact reindex F f hf h3 hm hr

end ResilientSurplus

/-! The large-order problem has bounded-support, exact-surplus counterexamples. -/

open Finset OMA.S_arxiv_2503_08406 ResilientSurplus

/-- The published matching-number-two bound in its finite surplus form. -/
def H1 : Prop := ∀ edges : Finset (Finset (Fin 114)),
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges 2 →
    IsResilient edges 2 →
    edges.card = 57 → False

/-- The larger matching numbers, on one bounded ambient order each and
with precisely one edge above the conjectured bound. -/
def H2 : Prop := ∀ (s : ℕ) (edges : Finset (Finset (Fin (2*((3*s+2).choose 3)+s)))),
    3 ≤ s →
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    IsResilient edges s →
    edges.card = (3*s+2).choose 3+1 → False

theorem main : H1 → H2 → OMA.R_arxiv_2503_08406_R1_H2_R1.H2 := by
  intro h2 hbig n s F hs hn _ h3 hm hr
  by_contra! hbad
  have hn2 : 2 ≤ n := by omega
  obtain ⟨W,hW,hWc,hWm,hWr⟩ := exact_surplus hn2 F h3 hm hr hbad
  have hnon : 0 < 2*((3*s+2).choose 3)+s := by omega
  obtain ⟨G,hGc,hG3,hGm,hGr⟩ := compress hn2 hnon le_rfl W
    (fun e he => h3 e (hW he)) hWm hWr
  have hc : G.card = (3*s+2).choose 3+1 := hGc.trans hWc
  by_cases he : s = 2
  · subst s
    exact h2 G hG3 hGm hGr hc
  · exact hbig s G (by omega) hG3 hGm hGr hc

end OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1
