import OMAStatements.S_arxiv_1910_06877
import Mathlib

open OMA.S_arxiv_1910_06877

-- Helper: compatibility across any n ≤ m in padicComp
private lemma padicComp_le_pow {l n m : ℕ} (hnm : n ≤ m) {A : Type} [CommGroup A] :
    powSubgroup l m A ≤ powSubgroup l n A := by
  rintro _ ⟨a, rfl⟩
  refine ⟨a ^ l ^ (m - n), ?_⟩
  change (a ^ l ^ (m - n)) ^ l ^ n = a ^ l ^ m
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hnm]

private lemma padicComp_compat {l : ℕ} {A : Type} [CommGroup A]
    (x : padicComp l A) {n m : ℕ} (hnm : n ≤ m) :
    QuotientGroup.map (powSubgroup l m A) (powSubgroup l n A)
      (MonoidHom.id A) (padicComp_le_pow hnm) (x.1 m) = x.1 n := by
  induction hnm with
  | refl =>
    generalize x.1 n = q
    induction q using QuotientGroup.induction_on with
    | H a => rfl
  | @step m hnm ih =>
    rw [← ih, ← x.2 m]
    generalize x.1 (m + 1) = q
    induction q using QuotientGroup.induction_on with
    | H a => rfl

private lemma padicComp_ext {l : ℕ} {A : Type} [CommGroup A] {x y : padicComp l A}
    (h : ∀ n, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

private lemma padicCompMap_apply_mk {l : ℕ} {A B : Type} [CommGroup A] [CommGroup B]
    (f : A →* B) (x : padicComp l A) (n : ℕ) (a : A) (ha : x.1 n = QuotientGroup.mk a) :
    (padicCompMap l f x).1 n = QuotientGroup.mk (f a) := by
  change QuotientGroup.map (powSubgroup l n A) (powSubgroup l n B) f _ (x.1 n) = QuotientGroup.mk (f a)
  rw [ha]; rfl

private lemma quotient_exists_mk {A : Type} [CommGroup A] (H : Subgroup A) (q : A ⧸ H) :
    ∃ a : A, q = QuotientGroup.mk a := by
  induction q using QuotientGroup.induction_on with | H a => exact ⟨a, rfl⟩

-- Helper: l-adic completion of Multiplicative ℤ is isomorphic to Multiplicative ℤ_[l]
private lemma zmod_quot_equiv (l n : ℕ) [Fact l.Prime] :
    ∃ e : (Multiplicative ℤ ⧸ powSubgroup l n (Multiplicative ℤ)) ≃* Multiplicative (ZMod (l ^ n)),
      ∀ z : ℤ, e (QuotientGroup.mk (Multiplicative.ofAdd z)) = Multiplicative.ofAdd (z : ZMod (l ^ n)) := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero n (Fact.out : l.Prime).ne_zero⟩
  let f : Multiplicative ℤ →* Multiplicative (ZMod (l ^ n)) :=
    { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z : ℤ) : ZMod (l ^ n))
      map_one' := by simp
      map_mul' := fun x y => by simp [Int.cast_add] }
  have hker : f.ker = powSubgroup l n (Multiplicative ℤ) := by
    ext x
    constructor
    · intro hx
      have hz : ((Multiplicative.toAdd x : ℤ) : ZMod (l ^ n)) = 0 := by
        simpa [f] using hx
      have hdvd : ((l ^ n : ℕ) : ℤ) ∣ Multiplicative.toAdd x :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      rcases hdvd with ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd k, ?_⟩
      apply Multiplicative.toAdd.injective
      change l ^ n • k = Multiplicative.toAdd x
      rw [nsmul_eq_mul, hk, mul_comm]
    · rintro ⟨a, rfl⟩
      show ((Multiplicative.toAdd (a ^ l ^ n) : ℤ) : ZMod (l ^ n)) = 0
      rw [toAdd_pow]
      rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    simp [f]
  let g : (Multiplicative ℤ ⧸ powSubgroup l n (Multiplicative ℤ)) →* Multiplicative (ZMod (l ^ n)) :=
    QuotientGroup.lift (powSubgroup l n (Multiplicative ℤ)) f (by rw [hker])
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H a =>
      have : a ∈ f.ker := hq
      rw [hker] at this
      exact (QuotientGroup.eq_one_iff a).mpr this
  have hg_surj : Function.Surjective g := by
    intro y
    rcases hsurj y with ⟨a, ha⟩
    exact ⟨QuotientGroup.mk a, ha⟩
  exact ⟨MulEquiv.ofBijective g ⟨hg_inj, hg_surj⟩, fun _ => rfl⟩

private lemma padicComp_int_equiv (l : ℕ) [Fact l.Prime] :
    let _ := padicCompCommGroup l (Multiplicative ℤ)
    ∃ e : padicComp l (Multiplicative ℤ) ≃* Multiplicative ℤ_[l],
      ∀ z : ℤ, e (toPadicComp l (Multiplicative ℤ) (Multiplicative.ofAdd z)) =
        Multiplicative.ofAdd (z : ℤ_[l]) := by
  let _ := padicCompCommGroup l (Multiplicative ℤ)
  have hp : l.Prime := Fact.out
  have : ∀ n : ℕ, NeZero (l ^ n) := fun n => ⟨pow_ne_zero n hp.ne_zero⟩
  choose eZ heZ using fun n : ℕ => zmod_quot_equiv l n
  -- Inverse map: ℤ_[l] → padicComp l (Multiplicative ℤ)
  let invHom : Multiplicative ℤ_[l] →* padicComp l (Multiplicative ℤ) :=
    { toFun := fun x =>
        ⟨fun n => (eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd x))),
         fun n => by
           set z := Multiplicative.toAdd x
           have hcast := PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) z
           have hlift : ∃ w : ℤ, ((w : ZMod (l ^ (n + 1)))) = PadicInt.toZModPow (n + 1) z :=
             ⟨((PadicInt.toZModPow (n + 1) z).val : ℤ), by simp⟩
           rcases hlift with ⟨w, hw⟩
           have hq1 : (eZ (n + 1)).symm (Multiplicative.ofAdd (PadicInt.toZModPow (n + 1) z)) =
               QuotientGroup.mk (Multiplicative.ofAdd w) := by
             apply (eZ (n + 1)).injective
             simp [heZ, hw]
           have hq2 : (eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n z)) =
               QuotientGroup.mk (Multiplicative.ofAdd w) := by
             apply (eZ n).injective
             rw [MulEquiv.apply_symm_apply, heZ, ← hcast, ← hw]
             congr 1
             change (ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))) (w : ZMod (l ^ (n + 1))) = (w : ZMod (l ^ n))
             rw [map_intCast]
           dsimp only
           calc QuotientGroup.map (powSubgroup l (n + 1) (Multiplicative ℤ))
                  (powSubgroup l n (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
                  (powSubgroup_le_succ l n (Multiplicative ℤ))
                  ((eZ (n + 1)).symm (Multiplicative.ofAdd (PadicInt.toZModPow (n + 1) z)))
               = QuotientGroup.map (powSubgroup l (n + 1) (Multiplicative ℤ))
                  (powSubgroup l n (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
                  (powSubgroup_le_succ l n (Multiplicative ℤ))
                  (QuotientGroup.mk (Multiplicative.ofAdd w)) := congrArg _ hq1
             _ = QuotientGroup.mk (Multiplicative.ofAdd w) := rfl
             _ = (eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n z)) := hq2.symm⟩
      map_one' := by
        apply padicComp_ext; intro n
        apply (eZ n).injective
        change eZ n ((eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd 1)))) = eZ n 1
        simp
      map_mul' := fun x y => by
        apply padicComp_ext; intro n
        apply (eZ n).injective
        change eZ n ((eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd (x * y))))) =
          eZ n ((eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd x))) *
                (eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd y))))
        simp [map_mul, map_add] }
  have hinv_inj : Function.Injective invHom := by
    intro x y hxy
    apply Multiplicative.toAdd.injective
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have h1 : (eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd x))) =
        (eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (Multiplicative.toAdd y))) :=
      congrArg (fun p : padicComp l (Multiplicative ℤ) => p.1 n) hxy
    exact Multiplicative.ofAdd.injective ((eZ n).symm.injective h1)
  have hinv_surj : Function.Surjective invHom := by
    intro f
    let a : ℕ → ℕ := fun n => (Multiplicative.toAdd (eZ n (f.1 n))).val
    have hmod_step : ∀ n : ℕ, a (n + 1) % l ^ n = a n := by
      intro n
      have hcomp := f.2 n
      have hq : ∃ w : ℤ, QuotientGroup.mk (s := powSubgroup l (n + 1) (Multiplicative ℤ)) (Multiplicative.ofAdd w) = f.1 (n + 1) := by
        generalize f.1 (n + 1) = q
        induction q using QuotientGroup.induction_on with
        | H z => exact ⟨Multiplicative.toAdd z, rfl⟩
      rcases hq with ⟨w, hw⟩
      have hfn : QuotientGroup.mk (s := powSubgroup l n (Multiplicative ℤ)) (Multiplicative.ofAdd w) = f.1 n := by
        calc QuotientGroup.mk (s := powSubgroup l n (Multiplicative ℤ)) (Multiplicative.ofAdd w)
            = QuotientGroup.map (powSubgroup l (n + 1) (Multiplicative ℤ))
                (powSubgroup l n (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
                (powSubgroup_le_succ l n (Multiplicative ℤ))
                (QuotientGroup.mk (Multiplicative.ofAdd w)) := rfl
          _ = QuotientGroup.map (powSubgroup l (n + 1) (Multiplicative ℤ))
                (powSubgroup l n (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
                (powSubgroup_le_succ l n (Multiplicative ℤ)) (f.1 (n + 1)) := congrArg _ hw
          _ = f.1 n := hcomp
      have h1 : (w : ZMod (l ^ (n + 1))) = Multiplicative.toAdd (eZ (n + 1) (f.1 (n + 1))) := by
        have := congrArg (fun t => Multiplicative.toAdd (eZ (n + 1) t)) hw
        rw [heZ] at this
        exact this
      have h2 : (w : ZMod (l ^ n)) = Multiplicative.toAdd (eZ n (f.1 n)) := by
        have := congrArg (fun t => Multiplicative.toAdd (eZ n t)) hfn
        rw [heZ] at this
        exact this
      have hcast : ((a (n + 1) : ℤ) : ZMod (l ^ n)) = ((a n : ℤ) : ZMod (l ^ n)) := by
        have ha1 : (a (n + 1) : ZMod (l ^ (n + 1))) = (w : ZMod (l ^ (n + 1))) := by
          dsimp [a]; rw [h1, ZMod.natCast_zmod_val]
        have ha2 : (a n : ZMod (l ^ n)) = (w : ZMod (l ^ n)) := by
          dsimp [a]; rw [h2, ZMod.natCast_zmod_val]
        have hc := congrArg (ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))) ha1
        simpa [ha2] using hc
      have hlt : a n < l ^ n := ZMod.val_lt _
      have hnat : (a (n + 1) : ZMod (l ^ n)) = (a n : ZMod (l ^ n)) := by simpa using hcast
      have := congrArg ZMod.val hnat
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this
    have hmod_le : ∀ {n m : ℕ}, n ≤ m → a m % l ^ n = a n := by
      intro n m hnm
      induction hnm with
      | refl => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
      | @step m hnm ih =>
        rw [← ih, ← hmod_step m]
        exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow l hnm)).symm
    have hdvd_le : ∀ {n m : ℕ}, n ≤ m → ((l ^ n : ℕ) : ℤ) ∣ (a m : ℤ) - (a n : ℤ) := by
      intro n m hnm
      have hm := hmod_le hnm
      have h1 : (a m : ZMod (l ^ n)) = (a n : ZMod (l ^ n)) := by
        rw [← ZMod.natCast_mod (a m), hm]
      have h2 : (((a m : ℤ) - (a n : ℤ) : ℤ) : ZMod (l ^ n)) = 0 := by
        push_cast; simp [h1]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
    -- Build z : ℤ_[l] as limit of Cauchy sequence in ℤ_[l]
    have hcau_z : CauchySeq (fun n : ℕ => ((a n : ℕ) : ℤ_[l])) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hl_gt : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hp.one_lt
      rcases exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hl_gt) with ⟨N, hN⟩
      refine ⟨N, fun j hj k hk => ?_⟩
      have hdj : ((l ^ N : ℕ) : ℤ_[l]) ∣ ((a j : ℤ) - (a N : ℤ) : ℤ_[l]) := by
        rcases hdvd_le hj with ⟨q, hq⟩
        exact ⟨q, by exact_mod_cast hq⟩
      have hdk : ((l ^ N : ℕ) : ℤ_[l]) ∣ ((a k : ℤ) - (a N : ℤ) : ℤ_[l]) := by
        rcases hdvd_le hk with ⟨q, hq⟩
        exact ⟨q, by exact_mod_cast hq⟩
      have hdiff : ((l ^ N : ℕ) : ℤ_[l]) ∣ ((a j : ℕ) : ℤ_[l]) - ((a k : ℕ) : ℤ_[l]) := by
        have := dvd_sub hdj hdk
        convert this using 1; push_cast; ring
      rw [dist_eq_norm]
      have hle : ‖((a j : ℕ) : ℤ_[l]) - ((a k : ℕ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) := by
        have h1 : ‖((l ^ N : ℕ) : ℤ_[l])‖ = (l : ℝ) ^ (-(N : ℤ)) := by
          simp
        rcases hdiff with ⟨q, hq⟩
        rw [hq, norm_mul, h1]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
      exact lt_of_le_of_lt hle hN
    rcases cauchySeq_tendsto_of_complete hcau_z with ⟨z, hz⟩
    refine ⟨Multiplicative.ofAdd z, ?_⟩
    apply padicComp_ext
    intro n
    apply (eZ n).injective
    have happ : eZ n ((invHom (Multiplicative.ofAdd z)).1 n) =
        Multiplicative.ofAdd (PadicInt.toZModPow n z) :=
      (eZ n).apply_symm_apply _
    rw [happ]
    apply Multiplicative.toAdd.injective
    change PadicInt.toZModPow n z = Multiplicative.toAdd (eZ n (f.1 n))
    have hl_pos : (0 : ℝ) < (l : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.pos) _
    have hclose : ∃ k ≥ n, ‖((a k : ℕ) : ℤ_[l]) - z‖ < (l : ℝ) ^ (-(n : ℤ)) := by
      rcases (Metric.tendsto_atTop.mp hz) ((l : ℝ) ^ (-(n : ℤ))) hl_pos with ⟨M, hM⟩
      exact ⟨max M n, le_max_right M n, by simpa [dist_eq_norm] using hM (max M n) (le_max_left M n)⟩
    rcases hclose with ⟨k, hkn, hk_norm⟩
    have hdvd_kz : ((l ^ n : ℕ) : ℤ_[l]) ∣ ((a k : ℕ) : ℤ_[l]) - z := by
      have hle := (PadicInt.norm_le_pow_iff_mem_span_pow (((a k : ℕ) : ℤ_[l]) - z) n).mp (le_of_lt hk_norm)
      rw [Ideal.mem_span_singleton] at hle
      simpa [Nat.cast_pow] using hle
    have hzk : PadicInt.toZModPow n z = ((a k : ℕ) : ZMod (l ^ n)) := by
      have h0 : PadicInt.toZModPow n (((a k : ℕ) : ℤ_[l]) - z) = 0 := by
        rcases hdvd_kz with ⟨q, hq⟩
        rw [hq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      rw [map_sub, map_natCast, sub_eq_zero] at h0
      exact h0.symm
    rw [hzk]
    have hmod_k : a k % l ^ n = a n := hmod_le hkn
    rw [← ZMod.natCast_mod (a k), hmod_k]
    exact ZMod.natCast_zmod_val _
  let e := (MulEquiv.ofBijective invHom ⟨hinv_inj, hinv_surj⟩).symm
  refine ⟨e, fun z => ?_⟩
  apply (MulEquiv.ofBijective invHom ⟨hinv_inj, hinv_surj⟩).injective
  rw [MulEquiv.apply_symm_apply]
  apply padicComp_ext; intro n
  apply (eZ n).injective
  change eZ n (QuotientGroup.mk (Multiplicative.ofAdd z)) =
    eZ n ((eZ n).symm (Multiplicative.ofAdd (PadicInt.toZModPow n (z : ℤ_[l]))))
  rw [heZ, MulEquiv.apply_symm_apply]
  congr 1
  exact (map_intCast (PadicInt.toZModPow n) z).symm

-- Helper: closed subgroup of a profinite abelian group is intersection of open subgroups containing it
private lemma exists_openSubgroup_ge_not_mem {U : Type} [CommGroup U]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [T2Space U] [TotallyDisconnectedSpace U]
    {K : Subgroup U} (hK : IsClosed (K : Set U)) {g : U} (hg : g ∉ K) :
    ∃ N : OpenSubgroup U, K ≤ N.toSubgroup ∧ g ∉ N := by
  have hsep : ∀ k ∈ (K : Set U), ∃ C : Set U, IsClopen C ∧ (1 : U) ∈ C ∧ g⁻¹ * k ∉ C := by
    intro k hk
    have hne : (1 : U) ≠ g⁻¹ * k := fun h => hg (by
      have : k = g := by
        have := congrArg (g * ·) h
        simpa using this.symm
      rwa [← this])
    rcases exists_isClopen_of_totally_separated hne with ⟨C, hC, h1C, hkC⟩
    exact ⟨C, hC, h1C, hkC⟩
  choose C hCclopen h1C hkC using fun k : K => hsep k.1 k.2
  have hcov : (K : Set U) ⊆ ⋃ k : K, ((fun x => g * x) '' C k)ᶜ := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    rintro ⟨c, hc, hgc⟩
    apply hkC ⟨x, hx⟩
    have : g⁻¹ * x = c := by rw [← hgc]; simp
    rwa [this]
  have hopen : ∀ k : K, IsOpen (((fun x => g * x) '' C k)ᶜ) := fun k => by
    have : (fun x => g * x) '' C k = (fun x => g⁻¹ * x) ⁻¹' C k := by
      ext x; constructor
      · rintro ⟨c, hc, rfl⟩; simpa [mul_assoc] using hc
      · intro hx; exact ⟨g⁻¹ * x, hx, by simp [mul_assoc]⟩
    rw [this]
    exact ((hCclopen k).isClosed.preimage (continuous_const.mul continuous_id)).isOpen_compl
  rcases hK.isCompact.elim_finite_subcover _ hopen hcov with ⟨t, ht⟩
  let W : Set U := ⋂ k ∈ t, C k
  have hWclopen : IsClopen W := by
    classical
    change IsClopen (⋂ k ∈ t, C k)
    clear ht
    induction t using Finset.induction_on with
    | empty => simpa using isClopen_univ
    | @insert a s _ ih =>
      simpa [Finset.set_biInter_insert] using (hCclopen a).inter ih
  have h1W : (1 : U) ∈ W := Set.mem_iInter₂.mpr (fun k _ => h1C k)
  have hWsub : W ⊆ ((fun x => g * x) ⁻¹' (K : Set U))ᶜ := by
    intro w hw hgw
    rcases Set.mem_iUnion₂.mp (ht hgw) with ⟨k, hkt, hnot⟩
    exact hnot ⟨w, Set.mem_iInter₂.mp hw k hkt, rfl⟩
  rcases IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hWclopen h1W with ⟨V, hVW⟩
  let Nsub : Subgroup U := K ⊔ V.toSubgroup
  have hNopen : IsOpen (Nsub : Set U) := by
    have : (Nsub : Set U) = ⋃ k : K, (fun x => k.1⁻¹ * x) ⁻¹' (V : Set U) := by
      ext x
      constructor
      · intro hx
        rcases Subgroup.mem_sup.mp hx with ⟨k, hk, v, hv, rfl⟩
        exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, by simpa using hv⟩
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨⟨k, hk⟩, hv⟩
        change x ∈ K ⊔ V.toSubgroup
        have : x = k * (k⁻¹ * x) := by group
        rw [this]
        exact mul_mem (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hv)
    rw [this]
    exact isOpen_iUnion fun k => V.isOpen.preimage (continuous_const.mul continuous_id)
  refine ⟨⟨Nsub, hNopen⟩, le_sup_left, ?_⟩
  intro hmem
  rcases Subgroup.mem_sup.mp hmem with ⟨k, hk, v, hv, rfl⟩
  have hv_inv : v⁻¹ ∈ V := inv_mem hv
  have hvW : v⁻¹ ∈ W := hVW hv_inv
  have hnotin := hWsub hvW
  apply hnotin
  change (k * v) * v⁻¹ ∈ K
  simpa [mul_assoc] using hk

private lemma powSubgroup_isClosed {U : Type} [CommGroup U]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [T2Space U]
    (l n : ℕ) : IsClosed (powSubgroup l n U : Set U) := by
  have hcont : Continuous (fun u : U => u ^ l ^ n) := continuous_pow _
  have hrange : (powSubgroup l n U : Set U) = Set.range (fun u : U => u ^ l ^ n) := rfl
  rw [hrange]
  exact (isCompact_range hcont).isClosed

private lemma openSubgroup_finite_quot {U : Type} [CommGroup U]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    (N : OpenSubgroup U) : Finite (U ⧸ N.toSubgroup) := by
  have hcov : (Set.univ : Set U) ⊆ ⋃ q : U ⧸ N.toSubgroup, QuotientGroup.mk ⁻¹' {q} := by
    intro u _; exact Set.mem_iUnion.mpr ⟨QuotientGroup.mk u, rfl⟩
  have hopen : ∀ q : U ⧸ N.toSubgroup, IsOpen (QuotientGroup.mk ⁻¹' {q} : Set U) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H u =>
      have : QuotientGroup.mk (s := N.toSubgroup) ⁻¹' {QuotientGroup.mk u} = (fun x => u⁻¹ * x) ⁻¹' N.toSubgroup := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
        exact ⟨fun h => by simpa [mul_inv_rev] using inv_mem h,
               fun h => by simpa [mul_inv_rev] using inv_mem h⟩
      rw [this]
      exact N.isOpen.preimage (continuous_const.mul continuous_id)
  rcases isCompact_univ.elim_finite_subcover _ hopen hcov with ⟨t, ht⟩
  have hsurj : ∀ q : U ⧸ N.toSubgroup, q ∈ t := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H u =>
      have hu := ht (Set.mem_univ u)
      rcases Set.mem_iUnion₂.mp hu with ⟨q', hq', hmem⟩
      have : q' = QuotientGroup.mk u := hmem.symm
      rwa [← this]
  exact @Finite.of_fintype (U ⧸ N.toSubgroup) ⟨t, fun q => hsurj q⟩

-- Primary projection in a finite abelian group Q:
-- If |Q| = l^e * b with gcd(l, b) = 1, pick u, v with u * l^e + v * b = 1;
-- then q ↦ q^(v*b) projects onto l-primary torsion and kills Q^(l^e).
private lemma primary_proj_spec {Q : Type} [CommGroup Q] [Fintype Q] (l : ℕ) (hl : l.Prime) :
    let e := (Fintype.card Q).factorization l
    ∃ π : Q →* Q,
      (∀ q : Q, (π q) ^ l ^ e = 1) ∧
      (∀ q : Q, q ∈ powSubgroup l e Q → π q = 1) ∧
      (∀ q : Q, (q ∈ lTorsion l Q) → π q = q) ∧
      (∀ (Q' : Type) [CommGroup Q'] [Fintype Q'] (f : Q →* Q') (q : Q),
        ∀ (π' : Q' →* Q'),
          (∀ q', (π' q') ^ l ^ (Fintype.card Q').factorization l = 1) →
          (∀ q', q' ∈ powSubgroup l ((Fintype.card Q').factorization l) Q' → π' q' = 1) →
          (∀ q', q' ∈ lTorsion l Q' → π' q' = q') →
          f (π q) = π' (f q)) := by
  intro e
  set m := Fintype.card Q
  have hm : 0 < m := Fintype.card_pos
  have hord : ∀ q : Q, q ^ m = 1 := fun q => by
    rw [show m = Nat.card Q from (Nat.card_eq_fintype_card).symm]
    exact pow_card_eq_one'
  set b := ordCompl[l] m
  have hfac : l ^ e * b = m := Nat.ordProj_mul_ordCompl_eq_self m l
  have hcop : Nat.Coprime (l ^ e) b := (Nat.coprime_ordCompl hl hm.ne').pow_left e
  set u := Nat.gcdA (l ^ e) b
  set v := Nat.gcdB (l ^ e) b
  have hbez : (l ^ e : ℤ) * u + (b : ℤ) * v = 1 := by
    have := Nat.gcd_eq_gcd_ab (l ^ e) b
    rw [hcop.gcd_eq_one] at this
    simpa using this.symm
  let π : Q →* Q := zpowGroupHom ((b : ℤ) * v)
  have hpow : ∀ q : Q, (π q) ^ l ^ e = 1 := by
    intro q
    change (q ^ ((b : ℤ) * v)) ^ l ^ e = 1
    rw [← zpow_natCast, ← zpow_mul,
        show (b : ℤ) * v * ((l ^ e : ℕ) : ℤ) = (m : ℤ) * v by rw [← hfac]; push_cast; ring,
        zpow_mul, zpow_natCast, hord q, one_zpow]
  have hkill : ∀ q : Q, q ∈ powSubgroup l e Q → π q = 1 := by
    rintro _ ⟨a, rfl⟩
    change (a ^ l ^ e) ^ ((b : ℤ) * v) = 1
    rw [← zpow_natCast, ← zpow_mul,
        show ((l ^ e : ℕ) : ℤ) * ((b : ℤ) * v) = (m : ℤ) * v by rw [← hfac]; push_cast; ring,
        zpow_mul, zpow_natCast, hord a, one_zpow]
  have hfix : ∀ q : Q, q ∈ lTorsion l Q → π q = q := by
    rintro q ⟨k, hk⟩
    have hq_e : q ^ l ^ e = 1 := by
      have h1 : orderOf q ∣ m := orderOf_dvd_card
      have h2 : orderOf q ∣ l ^ k := orderOf_dvd_iff_pow_eq_one.mpr hk
      have h3 : orderOf q ∣ Nat.gcd m (l ^ k) := Nat.dvd_gcd h1 h2
      have h4 : Nat.gcd m (l ^ k) ∣ l ^ e := by
        have hc : Nat.Coprime b (l ^ k) := (Nat.coprime_ordCompl hl hm.ne').symm.pow_right k
        have hd1 : Nat.gcd m (l ^ k) ∣ l ^ e * b := hfac.symm ▸ Nat.gcd_dvd_left m (l ^ k)
        have hcg : Nat.Coprime (Nat.gcd m (l ^ k)) b :=
          hc.symm.coprime_dvd_left (Nat.gcd_dvd_right m (l ^ k))
        exact hcg.dvd_of_dvd_mul_right hd1
      exact orderOf_dvd_iff_pow_eq_one.mp (h3.trans h4)
    change q ^ ((b : ℤ) * v) = q
    have h1 : q ^ ((l ^ e : ℤ) * u) = 1 := by
      rw [← Nat.cast_pow, zpow_mul, zpow_natCast, hq_e, one_zpow]
    calc q ^ ((b : ℤ) * v)
        = 1 * q ^ ((b : ℤ) * v) := (one_mul _).symm
      _ = q ^ ((l ^ e : ℤ) * u) * q ^ ((b : ℤ) * v) := by rw [h1]
      _ = q ^ ((l ^ e : ℤ) * u + (b : ℤ) * v) := (zpow_add _ _ _).symm
      _ = q ^ (1 : ℤ) := by rw [hbez]
      _ = q := zpow_one q
  refine ⟨π, hpow, hkill, hfix, ?_⟩
  intro Q' _ _ f q π' hpow' hkill' hfix'
  have hdecomp : q = π q * q ^ ((l ^ e : ℤ) * u) := by
    calc q = q ^ (1 : ℤ) := (zpow_one q).symm
      _ = q ^ ((l ^ e : ℤ) * u + (b : ℤ) * v) := by rw [hbez]
      _ = q ^ ((l ^ e : ℤ) * u) * q ^ ((b : ℤ) * v) := zpow_add _ _ _
      _ = π q * q ^ ((l ^ e : ℤ) * u) := mul_comm _ _
  have h1 : π' (f (π q)) = f (π q) := hfix' (f (π q)) ⟨e, by rw [← map_pow, hpow q, map_one]⟩
  have h2 : π' (f (q ^ ((l ^ e : ℤ) * u))) = 1 := by
    -- Wait: e might be < e', so use that (f (q ^ ((l^e)*u))) ^ b = 1, hence it's in powSubgroup l e' Q'!
    set y := f (q ^ ((l ^ e : ℤ) * u))
    have hyb : y ^ b = 1 := by
      dsimp [y]
      rw [← map_pow, ← zpow_natCast, ← zpow_mul,
          show (l ^ e : ℤ) * u * (b : ℤ) = (m : ℤ) * u by rw [← hfac]; push_cast; ring,
          zpow_mul, zpow_natCast, hord q, one_zpow, map_one]
    set e' := (Fintype.card Q').factorization l
    have hcop' : Nat.Coprime (l ^ e') b := (Nat.coprime_ordCompl hl hm.ne').pow_left e'
    have hbez' : (l ^ e' : ℤ) * Nat.gcdA (l ^ e') b + (b : ℤ) * Nat.gcdB (l ^ e') b = 1 := by
      have := Nat.gcd_eq_gcd_ab (l ^ e') b
      rw [hcop'.gcd_eq_one] at this; simpa using this.symm
    have hy_pow : y ∈ powSubgroup l e' Q' := by
      refine ⟨y ^ Nat.gcdA (l ^ e') b, ?_⟩
      change (y ^ Nat.gcdA (l ^ e') b) ^ l ^ e' = y
      calc (y ^ Nat.gcdA (l ^ e') b) ^ l ^ e'
          = y ^ ((l ^ e' : ℤ) * Nat.gcdA (l ^ e') b) := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_pow]
        _ = y ^ ((l ^ e' : ℤ) * Nat.gcdA (l ^ e') b) * 1 := (mul_one _).symm
        _ = y ^ ((l ^ e' : ℤ) * Nat.gcdA (l ^ e') b) * y ^ ((b : ℤ) * Nat.gcdB (l ^ e') b) := by
            congr 1
            rw [zpow_mul, zpow_natCast, hyb, one_zpow]
        _ = y ^ ((l ^ e' : ℤ) * Nat.gcdA (l ^ e') b + (b : ℤ) * Nat.gcdB (l ^ e') b) :=
            (zpow_add _ _ _).symm
        _ = y := by rw [hbez', zpow_one]
    exact hkill' y hy_pow
  calc f (π q) = π' (f (π q)) := h1.symm
    _ = π' (f (π q)) * 1 := (mul_one _).symm
    _ = π' (f (π q)) * π' (f (q ^ ((l ^ e : ℤ) * u))) := by rw [h2]
    _ = π' (f (π q * q ^ ((l ^ e : ℤ) * u))) := by rw [← map_mul, ← map_mul]
    _ = π' (f q) := by rw [← hdecomp]

private lemma finite_abelian_prod_proj {Q : Type} [CommGroup Q] [Fintype Q]
    (π : ∀ l : ℕ, l.Prime → Q →* Q)
    (hpow : ∀ l hl q, (π l hl q) ^ l ^ (Fintype.card Q).factorization l = 1)
    (hfix : ∀ l hl q, q ∈ lTorsion l Q → π l hl q = q)
    (hkill : ∀ l hl q, q ∈ powSubgroup l ((Fintype.card Q).factorization l) Q → π l hl q = 1)
    (q : Q) :
    ∏ l ∈ (Fintype.card Q).primeFactors.attach, π l.1 (Nat.prime_of_mem_primeFactors l.2) q = q := by
  set m := Fintype.card Q
  have hm : 0 < m := Fintype.card_pos
  -- Show for each prime p | m, projecting the product with π p gives π p q; and order divides m!
  have hprod_eq : ∀ p (hp : p ∈ m.primeFactors),
      π p (Nat.prime_of_mem_primeFactors hp)
        (∏ l ∈ m.primeFactors.attach, π l.1 (Nat.prime_of_mem_primeFactors l.2) q) =
      π p (Nat.prime_of_mem_primeFactors hp) q := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [map_prod]
    rw [Finset.prod_eq_single ⟨p, hp⟩]
    · exact hfix p hpp _ ⟨m.factorization p, hpow p hpp q⟩
    · intro l _ hne
      have hlp : l.1.Prime := Nat.prime_of_mem_primeFactors l.2
      have hne_val : l.1 ≠ p := fun h => hne (Subtype.ext h)
      have hcop : Nat.Coprime (p ^ m.factorization p) (l.1 ^ m.factorization l.1) :=
        ((Nat.coprime_primes hpp hlp).mpr hne_val.symm).pow _ _
      set y := π l.1 hlp q
      have hyl : y ^ l.1 ^ m.factorization l.1 = 1 := hpow l.1 hlp q
      have hbez := Nat.gcd_eq_gcd_ab (p ^ m.factorization p) (l.1 ^ m.factorization l.1)
      rw [hcop.gcd_eq_one] at hbez
      set A := Nat.gcdA (p ^ m.factorization p) (l.1 ^ m.factorization l.1)
      set B := Nat.gcdB (p ^ m.factorization p) (l.1 ^ m.factorization l.1)
      have hy_mem : y ∈ powSubgroup p (m.factorization p) Q := by
        refine ⟨y ^ A, ?_⟩
        change (y ^ A) ^ p ^ m.factorization p = y
        calc (y ^ A) ^ p ^ m.factorization p
            = y ^ (((p ^ m.factorization p : ℕ) : ℤ) * A) := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm]
          _ = y ^ (((p ^ m.factorization p : ℕ) : ℤ) * A) *
              y ^ (((l.1 ^ m.factorization l.1 : ℕ) : ℤ) * B) := by
              symm
              rw [show y ^ (((l.1 ^ m.factorization l.1 : ℕ) : ℤ) * B) = 1 by
                rw [zpow_mul, zpow_natCast, hyl, one_zpow], mul_one]
          _ = y ^ (((p ^ m.factorization p : ℕ) : ℤ) * A +
              ((l.1 ^ m.factorization l.1 : ℕ) : ℤ) * B) := (zpow_add _ _ _).symm
          _ = y := by rw [show ((p ^ m.factorization p : ℕ) : ℤ) * A +
              ((l.1 ^ m.factorization l.1 : ℕ) : ℤ) * B = 1 by simpa [A, B] using hbez.symm, zpow_one]
      exact hkill p hpp y hy_mem
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  -- For any element r : Q, if π p r = 1 for all p ∈ m.primeFactors, then r = 1.
  suffices hzero : ∀ r : Q, (∀ p (hp : p ∈ m.primeFactors), π p (Nat.prime_of_mem_primeFactors hp) r = 1) → r = 1 by
    apply eq_of_mul_inv_eq_one
    apply hzero
    intro p hp
    rw [map_mul, map_inv, hprod_eq p hp, mul_inv_cancel]
  intro r hr
  -- If π p r = 1 for all p | m, show orderOf r is not divisible by any prime p!
  by_contra hne
  have hord_ne : orderOf r ≠ 1 := by
    intro h1; exact hne (orderOf_eq_one_iff.mp h1)
  rcases Nat.exists_prime_and_dvd hord_ne with ⟨p, hpp, hp_dvd⟩
  have hp_mem : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, hp_dvd.trans orderOf_dvd_card, hm.ne'⟩
  -- Pick s = r ^ (orderOf r / p) of exact order p
  let s : Q := r ^ (orderOf r / p)
  have hs_ord : orderOf s = p := by
    have hpos : 0 < orderOf r := orderOf_pos r
    rw [orderOf_pow r, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd)]
    exact Nat.div_div_self hp_dvd hpos.ne'
  have hs_tors : s ∈ lTorsion p Q := ⟨1, by rw [pow_one, ← hs_ord, pow_orderOf_eq_one]⟩
  have h1 : π p hpp s = s := hfix p hpp s hs_tors
  have h2 : π p hpp s = 1 := by
    dsimp [s]; rw [map_pow, hr p hp_mem, one_pow]
  rw [h1] at h2
  rw [h2, orderOf_one] at hs_ord
  exact hpp.ne_one hs_ord.symm

-- Part 2 core: profinite abelian group U is isomorphic to ∏_l padicComp l U
private lemma profinite_to_prod_bijective {U : Type} [CommGroup U]
    [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [T2Space U] [TotallyDisconnectedSpace U] :
    let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 U) := fun l => padicCompCommGroup l.1 U
    Function.Bijective (fun u : U => (fun l : Nat.Primes => toPadicComp l.1 U u)) := by
  let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 U) := fun l => padicCompCommGroup l.1 U
  -- Use primary_proj_spec directly!
  let _ : ∀ N : OpenSubgroup U, Fintype (U ⧸ N.toSubgroup) :=
    fun N => @Fintype.ofFinite _ (openSubgroup_finite_quot N)
  choose πN hπN_pow hπN_kill hπN_fix hπN_nat using
    fun (N : OpenSubgroup U) (l : Nat.Primes) =>
      primary_proj_spec (Q := U ⧸ N.toSubgroup) l.1 l.2
  -- Lift πN N l ∘ mk : U →* U ⧸ N through U ⧸ powSubgroup l e U
  let liftProj : ∀ (N : OpenSubgroup U) (l : Nat.Primes),
      padicComp l.1 U →* (U ⧸ N.toSubgroup) := fun N l =>
    let e := (Fintype.card (U ⧸ N.toSubgroup)).factorization l.1
    let g : U →* (U ⧸ N.toSubgroup) := (πN N l).comp (QuotientGroup.mk' N.toSubgroup)
    have hle : powSubgroup l.1 e U ≤ g.ker := by
      rintro _ ⟨a, rfl⟩
      apply hπN_kill N l
      refine ⟨QuotientGroup.mk a, ?_⟩
      change (QuotientGroup.mk (s := N.toSubgroup) a) ^ l.1 ^ (Fintype.card (U ⧸ N.toSubgroup)).factorization l.1 =
        QuotientGroup.mk (s := N.toSubgroup) (a ^ l.1 ^ e)
      simp [e]
    (QuotientGroup.lift (powSubgroup l.1 e U) g hle).comp
      { toFun := fun x => x.1 e
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hlift_to : ∀ (N : OpenSubgroup U) (l : Nat.Primes) (u : U),
      liftProj N l (toPadicComp l.1 U u) = πN N l (QuotientGroup.mk u) :=
    fun _ _ _ => rfl
  have hlift_nat : ∀ (N₁ N₂ : OpenSubgroup U) (h : N₁ ≤ N₂) (l : Nat.Primes) (x : padicComp l.1 U),
      QuotientGroup.map N₁.toSubgroup N₂.toSubgroup (MonoidHom.id U) h (liftProj N₁ l x) =
      liftProj N₂ l x := by
    intro N₁ N₂ h l x
    set qmap := QuotientGroup.map N₁.toSubgroup N₂.toSubgroup (MonoidHom.id U) h
    set e₁ := (Fintype.card (U ⧸ N₁.toSubgroup)).factorization l.1
    set q := x.1 e₁
    have hlift_u : ∃ u : U, QuotientGroup.mk u = q := by
      induction q using QuotientGroup.induction_on with | H u => exact ⟨u, rfl⟩
    rcases hlift_u with ⟨u, hu⟩
    have hl1 : liftProj N₁ l x = πN N₁ l (QuotientGroup.mk u) := by
      dsimp [liftProj]; rw [show x.1 e₁ = q from rfl, ← hu]; rfl
    have hnat := hπN_nat N₁ l (U ⧸ N₂.toSubgroup) qmap (QuotientGroup.mk u)
      (πN N₂ l) (hπN_pow N₂ l) (hπN_kill N₂ l) (hπN_fix N₂ l)
    rw [hl1, hnat]
    have hmk : qmap (QuotientGroup.mk u) = QuotientGroup.mk u := rfl
    rw [hmk]
    set e₂ := (Fintype.card (U ⧸ N₂.toSubgroup)).factorization l.1
    have hdvd : Fintype.card (U ⧸ N₂.toSubgroup) ∣ Fintype.card (U ⧸ N₁.toSubgroup) := by
      have hsurj_q : Function.Surjective qmap := by
        intro q; rcases quotient_exists_mk _ q with ⟨u, rfl⟩; exact ⟨QuotientGroup.mk u, rfl⟩
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup qmap.ker
      have heq_c : Nat.card ((U ⧸ N₁.toSubgroup) ⧸ qmap.ker) = Nat.card (U ⧸ N₂.toSubgroup) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qmap hsurj_q).toEquiv
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hmul, heq_c]
      exact dvd_mul_right _ _
    have he : e₂ ≤ e₁ :=
      (Nat.factorization_le_iff_dvd Fintype.card_ne_zero Fintype.card_ne_zero).mpr hdvd l.1
    have hx₂ : x.1 e₂ = QuotientGroup.mk u := by
      rw [← padicComp_compat x he, show x.1 e₁ = q from rfl, ← hu]; rfl
    dsimp [liftProj]
    rw [hx₂]; rfl
  -- Define u_N(x) := ∏_{l ∈ |U/N|.primeFactors} liftProj N l (x l)
  let uN : (∀ l : Nat.Primes, padicComp l.1 U) → ∀ N : OpenSubgroup U, U ⧸ N.toSubgroup :=
    fun x N => ∏ l ∈ (Fintype.card (U ⧸ N.toSubgroup)).primeFactors.attach,
      liftProj N ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ (x (⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ : Nat.Primes))
  have huN_to : ∀ (u : U) (N : OpenSubgroup U),
      uN (fun l => toPadicComp l.1 U u) N = QuotientGroup.mk u := by
    intro u N
    dsimp [uN]
    refine (Finset.prod_congr rfl fun l _ => hlift_to N ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ u).trans ?_
    exact finite_abelian_prod_proj
      (fun l hl => πN N ⟨l, hl⟩)
      (fun l hl => hπN_pow N ⟨l, hl⟩)
      (fun l hl => hπN_fix N ⟨l, hl⟩)
      (fun l hl => hπN_kill N ⟨l, hl⟩)
      (QuotientGroup.mk u)
  have huN_nat : ∀ (x : ∀ l : Nat.Primes, padicComp l.1 U)
      (N₁ N₂ : OpenSubgroup U) (h : N₁ ≤ N₂),
      QuotientGroup.map N₁.toSubgroup N₂.toSubgroup (MonoidHom.id U) h (uN x N₁) = uN x N₂ := by
    intro x N₁ N₂ h
    dsimp [uN]
    rw [map_prod]
    set m₁ := Fintype.card (U ⧸ N₁.toSubgroup)
    set m₂ := Fintype.card (U ⧸ N₂.toSubgroup)
    have hsub : m₂.primeFactors ⊆ m₁.primeFactors := by
      have hdvd : m₂ ∣ m₁ := by
        let qm := QuotientGroup.map N₁.toSubgroup N₂.toSubgroup (MonoidHom.id U) (fun a ha => h ha)
        have hsurj_q : Function.Surjective qm := by
          intro q; rcases quotient_exists_mk _ q with ⟨u, rfl⟩; exact ⟨QuotientGroup.mk u, rfl⟩
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup qm.ker
        have heq_c : Nat.card ((U ⧸ N₁.toSubgroup) ⧸ qm.ker) = Nat.card (U ⧸ N₂.toSubgroup) :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qm hsurj_q).toEquiv
        dsimp [m₁, m₂]
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hmul, heq_c]
        exact dvd_mul_right _ _
      exact Nat.primeFactors_mono hdvd Fintype.card_ne_zero
    have hstep : ∀ l ∈ m₁.primeFactors.attach,
        QuotientGroup.map N₁.toSubgroup N₂.toSubgroup (MonoidHom.id U) h
          (liftProj N₁ ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ (x ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩)) =
        liftProj N₂ ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ (x ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩) :=
      fun l _ => hlift_nat N₁ N₂ h ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ _
    refine (Finset.prod_congr rfl hstep).trans ?_
    let emb : m₂.primeFactors ↪ m₁.primeFactors :=
      ⟨fun l => ⟨l.1, hsub l.2⟩, fun _ _ hab => Subtype.ext (congrArg (Subtype.val : m₁.primeFactors → ℕ) hab)⟩
    have hsub_prod : ∏ l ∈ m₁.primeFactors.attach,
        liftProj N₂ ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ (x ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩) =
      ∏ l ∈ m₂.primeFactors.attach.map emb,
        liftProj N₂ ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩ (x ⟨l.1, Nat.prime_of_mem_primeFactors l.2⟩) := by
      symm
      apply Finset.prod_subset (fun _ _ => Finset.mem_attach _ _)
      intro l _ hl_not
      have hnot_m2 : l.1 ∉ m₂.primeFactors := by
        intro hm2
        apply hl_not
        exact Finset.mem_map.mpr ⟨⟨l.1, hm2⟩, Finset.mem_attach _ _, rfl⟩
      have hlp : l.1.Prime := Nat.prime_of_mem_primeFactors l.2
      have hfac0 : m₂.factorization l.1 = 0 := by
        by_contra hne
        exact hnot_m2 (Nat.mem_primeFactors.mpr ⟨hlp,
          Nat.dvd_of_factorization_pos hne, Fintype.card_ne_zero⟩)
      have := hπN_pow N₂ ⟨l.1, hlp⟩
      have htriv : ∀ q : U ⧸ N₂.toSubgroup, πN N₂ ⟨l.1, hlp⟩ q = 1 := by
        intro q; have h := this q; change (πN N₂ ⟨l.1, hlp⟩ q) ^ l.1 ^ m₂.factorization l.1 = 1 at h; rw [hfac0] at h; simpa using h
      dsimp [liftProj]
      set q := (x ⟨l.1, hlp⟩).1 (m₂.factorization l.1)
      induction q using QuotientGroup.induction_on with
      | H u => exact htriv _
    exact hsub_prod.trans (Finset.prod_map _ _ _)
  constructor
  · -- Injectivity
    intro u₁ u₂ heq
    apply eq_of_mul_inv_eq_one
    by_contra hne
    have hclosed : IsClosed ((⊥ : Subgroup U) : Set U) := by
      simp
    rcases exists_openSubgroup_ge_not_mem hclosed (g := u₁ * u₂⁻¹) (by simpa using hne) with ⟨N, _, hnotN⟩
    apply hnotN
    have hu1 := huN_to u₁ N
    have hu2 := huN_to u₂ N
    dsimp only at heq
    rw [heq] at hu1
    have : QuotientGroup.mk (s := N.toSubgroup) u₁ = QuotientGroup.mk u₂ := hu1.symm.trans hu2
    exact (QuotientGroup.eq_one_iff (u₁ * u₂⁻¹)).mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, this, mul_inv_cancel])
  · -- Surjectivity
    intro x
    let S : OpenSubgroup U → Set U := fun N => QuotientGroup.mk (s := N.toSubgroup) ⁻¹' {uN x N}
    have hS_closed : ∀ N, IsClosed (S N) := fun N => by
      have hq : uN x N = QuotientGroup.mk (Quotient.out (uN x N)) := (Quotient.out_eq _).symm
      change IsClosed (QuotientGroup.mk (s := N.toSubgroup) ⁻¹' {uN x N})
      rw [hq]
      have : QuotientGroup.mk (s := N.toSubgroup) ⁻¹' {QuotientGroup.mk (Quotient.out (uN x N))} =
          (fun u => (Quotient.out (uN x N))⁻¹ * u) ⁻¹' (N.toSubgroup : Set U) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
        exact ⟨fun h => by simpa [mul_inv_rev] using inv_mem h,
               fun h => by simpa [mul_inv_rev] using inv_mem h⟩
      rw [this]
      exact (OpenSubgroup.isClosed N).preimage (continuous_const.mul continuous_id)
    have hS_ne : ∀ N, (S N).Nonempty := fun N => by
      refine ⟨Quotient.out (uN x N), ?_⟩
      change QuotientGroup.mk (Quotient.out (uN x N)) = uN x N
      exact Quotient.out_eq _
    have hS_dir : Directed (· ⊇ ·) S := fun N₁ N₂ => by
      refine ⟨N₁ ⊓ N₂, ?_, ?_⟩
      · intro u hu
        change QuotientGroup.mk u = uN x N₁
        rw [← huN_nat x (N₁ ⊓ N₂) N₁ inf_le_left]
        rw [show uN x (N₁ ⊓ N₂) = QuotientGroup.mk u from hu.symm]
        rfl
      · intro u hu
        change QuotientGroup.mk u = uN x N₂
        rw [← huN_nat x (N₁ ⊓ N₂) N₂ inf_le_right]
        rw [show uN x (N₁ ⊓ N₂) = QuotientGroup.mk u from hu.symm]
        rfl
    have hS_compact : ∀ N, IsCompact (S N) := fun N => (hS_closed N).isCompact
    rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      S hS_dir hS_ne hS_compact hS_closed with ⟨u, hu⟩
    refine ⟨u, funext fun l => padicComp_ext fun n => ?_⟩
    set q := (x l).1 n
    have hrep : ∃ g : U, QuotientGroup.mk g = q := by
      induction q using QuotientGroup.induction_on with | H g => exact ⟨g, rfl⟩
    rcases hrep with ⟨g, hg⟩
    change QuotientGroup.mk u = q
    rw [← hg]
    symm
    rw [QuotientGroup.eq]
    by_contra hnot
    rcases exists_openSubgroup_ge_not_mem (powSubgroup_isClosed l.1 n) hnot with ⟨N, hKN, hnotN⟩
    apply hnotN
    -- Every element of U ⧸ N satisfies y ^ (l ^ n) = 1, so |U ⧸ N| is a power of l!
    have hexp : ∀ y : U ⧸ N.toSubgroup, y ^ l.1 ^ n = 1 := by
      intro y
      induction y using QuotientGroup.induction_on with
      | H a =>
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hKN ⟨a, rfl⟩
    set mN := Fintype.card (U ⧸ N.toSubgroup)
    have hpm : mN.primeFactors ⊆ {l.1} := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ mN := Nat.dvd_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hpp⟩
      rcases exists_prime_orderOf_dvd_card p hp_dvd with ⟨y, hy⟩
      have h1 : y ^ l.1 ^ n = 1 := hexp y
      have h2 : p ∣ l.1 ^ n := by rw [← hy]; exact orderOf_dvd_iff_pow_eq_one.mpr h1
      have h3 : p ∣ l.1 := hpp.dvd_of_dvd_pow h2
      rw [Finset.mem_singleton]
      exact (Nat.prime_dvd_prime_iff_eq hpp l.2).mp h3
    have huN_eq : uN x N = QuotientGroup.mk g := by
      by_cases hl_mem : l.1 ∈ mN.primeFactors
      · have hpf : mN.primeFactors = {l.1} :=
          Finset.Subset.antisymm hpm (Finset.singleton_subset_iff.mpr hl_mem)
        dsimp [uN]
        have hsing : ∀ (l' : mN.primeFactors), l'.1 = l.1 := by
          intro l'; exact Finset.mem_singleton.mp (hpm l'.2)
        rw [Finset.prod_eq_single ⟨l.1, hl_mem⟩]
        · dsimp [liftProj]
          set eN := mN.factorization l.1
          set MN := max n eN
          have hrepM : ∃ gM : U, QuotientGroup.mk gM = (x l).1 MN := by
            generalize (x l).1 MN = qM
            induction qM using QuotientGroup.induction_on with | H a => exact ⟨a, rfl⟩
          rcases hrepM with ⟨gM, hgM⟩
          have hxe : (x l).1 eN = QuotientGroup.mk gM := by
            rw [← padicComp_compat (x l) (le_max_right n eN), ← hgM]; rfl
          have hxn : (x l).1 n = QuotientGroup.mk gM := by
            rw [← padicComp_compat (x l) (le_max_left n eN), ← hgM]; rfl
          have hgM_eq : QuotientGroup.mk (s := N.toSubgroup) gM = QuotientGroup.mk g := by
            rw [QuotientGroup.eq]
            apply hKN
            exact QuotientGroup.eq.mp (hg.trans hxn).symm
          have hxeq : (x ⟨l.1, l.2⟩).1 ((Fintype.card (U ⧸ N.toSubgroup)).factorization l.1) = QuotientGroup.mk gM := hxe
          rw [hxeq]
          change πN N l (QuotientGroup.mk gM) = QuotientGroup.mk g
          rw [hgM_eq]
          exact hπN_fix N l (QuotientGroup.mk g) ⟨n, hexp _⟩
        · intro l' _ hne; exact (hne (Subtype.ext (hsing l'))).elim
        · intro hnot'; exact (hnot' (Finset.mem_attach _ _)).elim
      · have hcard1 : mN = 1 := by
          by_contra hne1
          rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hpp, hpd⟩
          have hp_mem := Nat.mem_primeFactors.mpr ⟨hpp, hpd, Fintype.card_ne_zero⟩
          have := Finset.mem_singleton.mp (hpm hp_mem)
          subst this
          exact hl_mem hp_mem
        have : Subsingleton (U ⧸ N.toSubgroup) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        exact Subsingleton.elim _ _
    have hu_in_S : QuotientGroup.mk u = uN x N := Set.mem_iInter.mp hu N
    rw [huN_eq] at hu_in_S
    exact (QuotientGroup.eq.mp hu_in_S.symm)

-- Part 3 helper: l-primary torsion of a finite abelian group equals its l-adic completion
private lemma finite_lTorsion_equiv_padicComp {F_u : Type} [CommGroup F_u] [Fintype F_u]
    (l : ℕ) (hl : l.Prime) :
    let _ := padicCompCommGroup l F_u
    ∃ e : lTorsion l F_u ≃* padicComp l F_u,
      ∀ x : lTorsion l F_u, e x = toPadicComp l F_u x.1 := by
  let _ := padicCompCommGroup l F_u
  set m := Fintype.card F_u
  have hm : 0 < m := Fintype.card_pos
  set a := m.factorization l
  set b := ordCompl[l] m
  have hfac : l ^ a * b = m := Nat.ordProj_mul_ordCompl_eq_self m l
  have hcop : Nat.Coprime (l ^ a) b := (Nat.coprime_ordCompl hl hm.ne').pow_left a
  let f : lTorsion l F_u →* padicComp l F_u :=
    (toPadicComp l F_u).comp (lTorsion l F_u).subtype
  have hbez : ∀ n : ℕ, (l ^ n : ℤ) * Nat.gcdA (l ^ n) b + (b : ℤ) * Nat.gcdB (l ^ n) b = 1 := by
    intro n
    have hc : Nat.Coprime (l ^ n) b := (Nat.coprime_ordCompl hl hm.ne').pow_left n
    have := Nat.gcd_eq_gcd_ab (l ^ n) b
    rw [hc.gcd_eq_one] at this; simpa using this.symm
  have hord : ∀ x : F_u, x ^ m = 1 := fun x => by
    rw [show m = Nat.card F_u from (Nat.card_eq_fintype_card).symm]
    exact pow_card_eq_one'
  have htor_exp : ∀ x : F_u, x ∈ lTorsion l F_u → x ^ l ^ a = 1 := by
    rintro x ⟨k, hk⟩
    have h1 : orderOf x ∣ m := orderOf_dvd_card
    have h2 : orderOf x ∣ l ^ k := orderOf_dvd_iff_pow_eq_one.mpr hk
    have h3 : orderOf x ∣ Nat.gcd m (l ^ k) := Nat.dvd_gcd h1 h2
    have h4 : Nat.gcd m (l ^ k) ∣ l ^ a := by
      have hc : Nat.Coprime b (l ^ k) := (Nat.coprime_ordCompl hl hm.ne').symm.pow_right k
      have hd1 : Nat.gcd m (l ^ k) ∣ l ^ a * b := hfac.symm ▸ Nat.gcd_dvd_left m (l ^ k)
      have hcg : Nat.Coprime (Nat.gcd m (l ^ k)) b :=
        hc.symm.coprime_dvd_left (Nat.gcd_dvd_right m (l ^ k))
      exact hcg.dvd_of_dvd_mul_right hd1
    exact orderOf_dvd_iff_pow_eq_one.mp (h3.trans h4)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    apply Subtype.ext
    have hxa : x.1 ∈ powSubgroup l a F_u := by
      have h1 : (f x).1 a = 1 := congrArg (fun p => p.1 a) hx
      exact (QuotientGroup.eq_one_iff x.1).mp h1
    rcases hxa with ⟨y, hy⟩
    have hxb : x.1 ^ b = 1 := by
      change y ^ l ^ a = x.1 at hy
      rw [← hy, show (y ^ l ^ a) ^ b = y ^ (l ^ a * b) from (pow_mul y _ _).symm, hfac, hord y]
    have hxla : x.1 ^ l ^ a = 1 := htor_exp x.1 x.2
    calc x.1 = x.1 ^ (1 : ℤ) := (zpow_one _).symm
      _ = x.1 ^ ((l ^ a : ℤ) * Nat.gcdA (l ^ a) b + (b : ℤ) * Nat.gcdB (l ^ a) b) := by
          rw [hbez a]
      _ = x.1 ^ ((l ^ a : ℤ) * Nat.gcdA (l ^ a) b) * x.1 ^ ((b : ℤ) * Nat.gcdB (l ^ a) b) :=
          zpow_add _ _ _
      _ = 1 * 1 := by
          rw [← Nat.cast_pow, zpow_mul, zpow_natCast, hxla, one_zpow, zpow_mul, zpow_natCast, hxb, one_zpow]
      _ = 1 := one_mul 1
  have hf_surj : Function.Surjective f := by
    intro y
    set u0 := Nat.gcdA (l ^ a) b
    set v0 := Nat.gcdB (l ^ a) b
    have hbez0 : (l ^ a : ℤ) * u0 + (b : ℤ) * v0 = 1 := hbez a
    have hrep : ∀ n, ∃ g : F_u, QuotientGroup.mk g = y.1 n := fun n => by
      generalize y.1 n = q
      induction q using QuotientGroup.induction_on with | H g => exact ⟨g, rfl⟩
    rcases hrep a with ⟨g₀, hg₀⟩
    let x : lTorsion l F_u := ⟨g₀ ^ ((b : ℤ) * v0), ⟨a, by
      rw [← zpow_natCast, ← zpow_mul,
          show (b : ℤ) * v0 * ((l ^ a : ℕ) : ℤ) = (m : ℤ) * v0 by rw [← hfac]; push_cast; ring,
          zpow_mul, zpow_natCast, hord g₀, one_zpow]⟩⟩
    refine ⟨x, padicComp_ext fun n => ?_⟩
    set k := max n a
    have h1 : QuotientGroup.map (powSubgroup l k F_u) (powSubgroup l n F_u)
        (MonoidHom.id F_u) (padicComp_le_pow (le_max_left n a)) (y.1 k) = y.1 n :=
      padicComp_compat y (le_max_left n a)
    rw [← h1]
    rcases hrep k with ⟨gk, hgk⟩
    rw [← hgk]
    have hga : QuotientGroup.mk (s := powSubgroup l a F_u) gk = QuotientGroup.mk g₀ := by
      calc QuotientGroup.mk (s := powSubgroup l a F_u) gk
          = QuotientGroup.map (powSubgroup l k F_u) (powSubgroup l a F_u) (MonoidHom.id F_u)
              (padicComp_le_pow (le_max_right n a)) (QuotientGroup.mk gk) := rfl
        _ = QuotientGroup.map (powSubgroup l k F_u) (powSubgroup l a F_u) (MonoidHom.id F_u)
              (padicComp_le_pow (le_max_right n a)) (y.1 k) := congrArg _ hgk
        _ = y.1 a := padicComp_compat y (le_max_right n a)
        _ = QuotientGroup.mk g₀ := hg₀.symm
    have hpow_eq : gk ^ ((b : ℤ) * v0) = g₀ ^ ((b : ℤ) * v0) := by
      have hd : g₀⁻¹ * gk ∈ powSubgroup l a F_u := QuotientGroup.eq.mp hga.symm
      rcases hd with ⟨w, hw⟩
      have h1' : (g₀⁻¹ * gk) ^ ((b : ℤ) * v0) = 1 := by
        change w ^ l ^ a = g₀⁻¹ * gk at hw
        rw [← hw]
        rw [← zpow_natCast, ← zpow_mul,
            show ((l ^ a : ℕ) : ℤ) * ((b : ℤ) * v0) = (m : ℤ) * v0 by rw [← hfac]; push_cast; ring,
            zpow_mul, zpow_natCast, hord w, one_zpow]
      rw [mul_zpow, inv_zpow] at h1'
      exact eq_of_inv_mul_eq_one h1' |>.symm
    change QuotientGroup.mk (s := powSubgroup l n F_u) (g₀ ^ ((b : ℤ) * v0)) = QuotientGroup.mk gk
    rw [← hpow_eq, QuotientGroup.eq]
    apply padicComp_le_pow (le_max_left n a)
    have hdiff : (gk ^ ((b : ℤ) * v0))⁻¹ * gk = gk ^ ((l ^ a : ℤ) * u0) := by
      have := zpow_add gk ((b : ℤ) * v0) ((l ^ a : ℤ) * u0)
      rw [add_comm, hbez0, zpow_one] at this
      exact (eq_inv_mul_of_mul_eq this.symm).symm
    rw [hdiff]
    have hda : (gk ^ ((l ^ a : ℤ) * u0)) ^ b = 1 := by
      rw [← zpow_natCast, ← zpow_mul,
          show (l ^ a : ℤ) * u0 * (b : ℤ) = (m : ℤ) * u0 by rw [← hfac]; push_cast; ring,
          zpow_mul, zpow_natCast, hord gk, one_zpow]
    set w := gk ^ ((l ^ a : ℤ) * u0)
    refine ⟨w ^ Nat.gcdA (l ^ k) b, ?_⟩
    change (w ^ Nat.gcdA (l ^ k) b) ^ l ^ k = w
    calc (w ^ Nat.gcdA (l ^ k) b) ^ l ^ k
        = w ^ (((l ^ k : ℕ) : ℤ) * Nat.gcdA (l ^ k) b) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]
      _ = w ^ (((l ^ k : ℕ) : ℤ) * Nat.gcdA (l ^ k) b) * 1 := (mul_one _).symm
      _ = w ^ (((l ^ k : ℕ) : ℤ) * Nat.gcdA (l ^ k) b) * w ^ ((b : ℤ) * Nat.gcdB (l ^ k) b) := by
          congr 1
          rw [zpow_mul, zpow_natCast, hda, one_zpow]
      _ = w ^ (((l ^ k : ℕ) : ℤ) * Nat.gcdA (l ^ k) b + (b : ℤ) * Nat.gcdB (l ^ k) b) :=
          (zpow_add _ _ _).symm
      _ = w := by rw [Nat.cast_pow, hbez k, zpow_one]
  exact ⟨MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06877.main := by
  intro M _ val hsurj _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: padicComp l (Multiplicative ℤ) ≃* Multiplicative ℤ_[l]
    intro l
    let _ : Fact l.1.Prime := ⟨l.2⟩
    exact padicComp_int_equiv l.1
  · -- Part 2: pullback isomorphism
    let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 M) := fun l => padicCompCommGroup l.1 M
    let _ : ∀ l : Nat.Primes, CommGroup (padicComp l.1 (Multiplicative ℤ)) :=
      fun l => padicCompCommGroup l.1 (Multiplicative ℤ)
    rcases hsurj (Multiplicative.ofAdd 1) with ⟨π, hπ⟩
    -- Split M ≃* val.ker × Multiplicative ℤ
    let splitEquiv : (val.ker × Multiplicative ℤ) ≃* M :=
      { toFun := fun p => p.1.1 * π ^ Multiplicative.toAdd p.2
        invFun := fun m =>
          (⟨m * (π ^ Multiplicative.toAdd (val m))⁻¹, by
              change val (m * (π ^ Multiplicative.toAdd (val m))⁻¹) = 1
              rw [map_mul, map_inv, map_zpow, hπ]
              apply Multiplicative.toAdd.injective
              simp⟩,
           val m)
        left_inv := fun ⟨⟨u, hu⟩, z⟩ => by
          apply Prod.ext
          · apply Subtype.ext
            have hval : val (u * π ^ Multiplicative.toAdd z) = z := by
              rw [map_mul, hu, one_mul, map_zpow, hπ]
              apply Multiplicative.toAdd.injective; simp
            dsimp only
            rw [hval, mul_inv_cancel_right]
          · dsimp only
            rw [map_mul, hu, one_mul, map_zpow, hπ]
            apply Multiplicative.toAdd.injective; simp
        right_inv := fun m => by simp [mul_assoc]
        map_mul' := fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ => by
          simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, toAdd_mul, zpow_add]
          ac_rfl }

    have hbijU := profinite_to_prod_bijective (U := val.ker)
    constructor
    · -- Injectivity of toPullbackHom val
      intro m₁ m₂ heq
      have hv : val m₁ = val m₂ := congrArg (fun p => p.1.2) heq
      have hu_eq : (splitEquiv.symm m₁).1 = (splitEquiv.symm m₂).1 := by
        apply hbijU.1
        funext l
        have hm := congrArg (fun p => p.1.1 l) heq
        change toPadicComp l.1 M m₁ = toPadicComp l.1 M m₂ at hm
        have hpr := congrArg (padicCompMap l.1 ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom)) hm
        exact padicComp_ext fun n => by
          have h1 := padicCompMap_apply_mk ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom)
            (toPadicComp l.1 M m₁) n m₁ rfl
          have h2 := padicCompMap_apply_mk ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom)
            (toPadicComp l.1 M m₂) n m₂ rfl
          exact h1.symm.trans ((congrArg (fun p => p.1 n) hpr).trans h2)
      apply splitEquiv.symm.injective
      exact Prod.ext hu_eq hv
    · -- Surjectivity of toPullbackHom val
      rintro ⟨⟨x, z⟩, hcompat⟩
      let xU : ∀ l : Nat.Primes, padicComp l.1 val.ker := fun l =>
        padicCompMap l.1 ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom) (x l)
      rcases hbijU.2 xU with ⟨u, hu⟩
      refine ⟨splitEquiv (u, z), Subtype.ext (Prod.ext (funext fun l => ?_) ?_)⟩
      · -- show toPadicComp l M (splitEquiv (u, z)) = x l
        let inclZ : Multiplicative ℤ →* M :=
          { toFun := fun w => π ^ Multiplicative.toAdd w
            map_one' := by simp
            map_mul' := fun a b => by simp [zpow_add] }
        have h1 := congrFun hu l
        have hsec : ∀ w, val (inclZ w) = w := fun w => by
          dsimp [inclZ]; rw [map_zpow, hπ]; apply Multiplicative.toAdd.injective; simp
        have hfact : ∀ w : padicComp l.1 M,
            padicCompMap l.1 val.ker.subtype
              (padicCompMap l.1 ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom) w) *
            padicCompMap l.1 inclZ (padicCompMap l.1 val w) = w := fun w =>
          padicComp_ext fun n => by
            rcases quotient_exists_mk _ (w.1 n) with ⟨m, hm⟩
            have h1 := padicCompMap_apply_mk ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom) w n m hm
            have h2 := padicCompMap_apply_mk val.ker.subtype
              (padicCompMap l.1 ((MonoidHom.fst _ _).comp splitEquiv.symm.toMonoidHom) w) n (splitEquiv.symm m).1 h1
            have h3 := padicCompMap_apply_mk val w n m hm
            have h4 := padicCompMap_apply_mk inclZ (padicCompMap l.1 val w) n (val m) h3
            change (padicCompMap l.1 val.ker.subtype _).1 n * (padicCompMap l.1 inclZ _).1 n = w.1 n
            rw [h2, h4, ← QuotientGroup.mk_mul, hm]
            congr 1
            simp [inclZ, splitEquiv]
        change toPadicComp l.1 M (u.1 * inclZ z) = x l
        rw [map_mul, ← hfact (x l), hcompat l]
        congr 1
        · change toPadicComp l.1 M u.1 = padicCompMap l.1 val.ker.subtype (xU l)
          rw [← h1]
          exact padicComp_ext fun _ => rfl
      · change val (u.1 * π ^ Multiplicative.toAdd z) = z
        rw [map_mul, u.2, one_mul, map_zpow, hπ]
        apply Multiplicative.toAdd.injective; simp
  · -- Part 3: short exact sequence for l ≠ p (i.e. res.ker l-divisible)
    intro l F_u _ _ res hres_surj hres_div
    let _ := padicCompCommGroup l.1 M
    let _ := padicCompCommGroup l.1 val.ker
    let _ := padicCompCommGroup l.1 F_u
    let _ := padicCompCommGroup l.1 (Multiplicative ℤ)
    -- Step 1: res.ker ≤ powSubgroup l n val.ker for all n
    have hker_le : ∀ n : ℕ, res.ker ≤ powSubgroup l.1 n val.ker := by
      intro n
      induction n with
      | zero =>
        intro u _
        exact ⟨u, by simp⟩
      | succ n ih =>
        intro u hu
        rcases hres_div u hu with ⟨v, hv, hvl⟩
        rcases ih hv with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change w ^ l.1 ^ (n + 1) = u
        rw [pow_succ, pow_mul, show w ^ l.1 ^ n = v from hw, hvl]
    -- Step 2: padicCompMap l.1 res : padicComp l.1 val.ker →* padicComp l.1 F_u is bijective
    have hres_comp_bij : Function.Bijective (padicCompMap l.1 res) := by
      have hlev_bij : ∀ n : ℕ, Function.Bijective
          (QuotientGroup.map (powSubgroup l.1 n val.ker) (powSubgroup l.1 n F_u) res
            (by rintro _ ⟨a, rfl⟩; exact ⟨res a, (map_pow res a (l.1 ^ n)).symm⟩)) := by
        intro n
        constructor
        · intro q₁ q₂ heq
          induction q₁ using QuotientGroup.induction_on with | H u₁ =>
          induction q₂ using QuotientGroup.induction_on with | H u₂ =>
          have hmem : res (u₁⁻¹ * u₂) ∈ powSubgroup l.1 n F_u := by
            rw [map_mul, map_inv]
            exact QuotientGroup.eq.mp heq
          rcases hmem with ⟨y, hy⟩
          rcases hres_surj y with ⟨v, rfl⟩
          have hmem_ker : (v ^ l.1 ^ n)⁻¹ * (u₁⁻¹ * u₂) ∈ res.ker := by
            change res ((v ^ l.1 ^ n)⁻¹ * (u₁⁻¹ * u₂)) = 1
            rw [map_mul, map_inv, map_pow, show res v ^ l.1 ^ n = res (u₁⁻¹ * u₂) from hy, inv_mul_cancel]
          rcases hker_le n hmem_ker with ⟨w, hw⟩
          rw [QuotientGroup.eq]
          refine ⟨v * w, ?_⟩
          change (v * w) ^ l.1 ^ n = u₁⁻¹ * u₂
          rw [mul_pow, show w ^ l.1 ^ n = (v ^ l.1 ^ n)⁻¹ * (u₁⁻¹ * u₂) from hw, mul_inv_cancel_left]
        · intro q
          induction q using QuotientGroup.induction_on with | H y =>
          rcases hres_surj y with ⟨u, rfl⟩
          exact ⟨QuotientGroup.mk u, rfl⟩
      constructor
      · intro x₁ x₂ hxy
        exact padicComp_ext fun n => (hlev_bij n).1 (congrArg (fun p => p.1 n) hxy)
      · intro y
        choose pre hpre using fun n => (hlev_bij n).2 (y.1 n)
        refine ⟨⟨pre, fun n => ?_⟩, padicComp_ext hpre⟩
        apply (hlev_bij n).1
        rw [hpre n, ← y.2 n, ← hpre (n + 1)]
        generalize pre (n + 1) = q
        induction q using QuotientGroup.induction_on with | H u => rfl
    let resEquiv := MulEquiv.ofBijective (padicCompMap l.1 res) hres_comp_bij
    rcases finite_lTorsion_equiv_padicComp (F_u := F_u) l.1 l.2 with ⟨torEquiv, _⟩
    let ι : lTorsion l.1 F_u →* padicComp l.1 M :=
      (padicCompMap l.1 val.ker.subtype).comp (resEquiv.symm.toMonoidHom.comp torEquiv.toMonoidHom)
    rcases hsurj (Multiplicative.ofAdd 1) with ⟨π, hπ⟩
    let inclZ : Multiplicative ℤ →* M :=
      { toFun := fun w => π ^ Multiplicative.toAdd w
        map_one' := by simp
        map_mul' := fun a b => by simp [zpow_add] }
    have hsec : ∀ w, val (inclZ w) = w := fun w => by
      dsimp [inclZ]; rw [map_zpow, hπ]; apply Multiplicative.toAdd.injective; simp
    let projU : M →* val.ker :=
      { toFun := fun m => ⟨m * (inclZ (val m))⁻¹, by
          change val (m * (inclZ (val m))⁻¹) = 1
          rw [map_mul, map_inv, hsec, mul_inv_cancel]⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp [map_mul]; ac_rfl) }
    have hsub_inj : Function.Injective (padicCompMap l.1 val.ker.subtype) := by
      rw [injective_iff_map_eq_one]
      intro x hx
      apply padicComp_ext; intro n
      have h1 : (padicCompMap l.1 val.ker.subtype x).1 n = 1 := congrArg (fun p => p.1 n) hx
      rcases quotient_exists_mk _ (x.1 n) with ⟨u, hu⟩
      have hm := padicCompMap_apply_mk val.ker.subtype x n u hu
      rw [h1] at hm
      have hp_eq : QuotientGroup.mk (s := powSubgroup l.1 n val.ker) (projU u.1) = 1 := by
        have h2 := congrArg (QuotientGroup.map (powSubgroup l.1 n M) (powSubgroup l.1 n val.ker) projU (by
          rintro _ ⟨m, rfl⟩; exact ⟨projU m, (map_pow projU m (l.1 ^ n)).symm⟩)) hm
        simpa using h2.symm
      rw [hu]
      change QuotientGroup.mk (s := powSubgroup l.1 n val.ker) u = 1
      have : projU u.1 = u := Subtype.ext (by simp [projU, show val u.1 = 1 from u.2])
      rwa [← this]
    refine ⟨ι, ?_, ?_, ?_⟩
    · exact hsub_inj.comp (resEquiv.symm.injective.comp torEquiv.injective)
    · ext w
      constructor
      · rintro ⟨t, rfl⟩
        change padicCompMap l.1 val (padicCompMap l.1 val.ker.subtype (resEquiv.symm (torEquiv t))) = 1
        apply padicComp_ext; intro n
        rcases quotient_exists_mk _ ((resEquiv.symm (torEquiv t)).1 n) with ⟨u, hu⟩
        have h1 := padicCompMap_apply_mk val.ker.subtype (resEquiv.symm (torEquiv t)) n u hu
        have h2 := padicCompMap_apply_mk val (padicCompMap l.1 val.ker.subtype (resEquiv.symm (torEquiv t))) n u.1 h1
        rw [h2, u.2]; rfl
      · intro hw
        change padicCompMap l.1 val w = 1 at hw
        let xU := padicCompMap l.1 projU w
        refine ⟨torEquiv.symm (resEquiv xU), ?_⟩
        change padicCompMap l.1 val.ker.subtype (resEquiv.symm (torEquiv (torEquiv.symm (resEquiv xU)))) = w
        simp only [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
        apply padicComp_ext; intro n
        have hwn : (padicCompMap l.1 val w).1 n = 1 := congrArg (fun p => p.1 n) hw
        rcases quotient_exists_mk _ (w.1 n) with ⟨m, hm⟩
        have h1 := padicCompMap_apply_mk projU w n m hm
        have h2 := padicCompMap_apply_mk val.ker.subtype (padicCompMap l.1 projU w) n (projU m) h1
        have h3 := padicCompMap_apply_mk val w n m hm
        rw [h3] at hwn
        rw [h2, hm]
        have hval_pow : val m ∈ powSubgroup l.1 n (Multiplicative ℤ) :=
          (QuotientGroup.eq_one_iff (val m)).mp hwn
        rcases hval_pow with ⟨z, hz⟩
        rw [QuotientGroup.eq]
        refine ⟨inclZ z, ?_⟩
        change inclZ z ^ l.1 ^ n = (projU m).1⁻¹ * m
        dsimp [projU]
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, ← map_pow]
        exact congrArg inclZ hz
    · intro y
      refine ⟨padicCompMap l.1 inclZ y, padicComp_ext fun n => ?_⟩
      rcases quotient_exists_mk _ (y.1 n) with ⟨z, hz⟩
      have h1 := padicCompMap_apply_mk inclZ y n z hz
      have h2 := padicCompMap_apply_mk val (padicCompMap l.1 inclZ y) n (inclZ z) h1
      rw [h2, hz, hsec]
