import OMAStatements.S_mo_486827

/-!
Source: https://mathoverflow.net/questions/486827
Credit: @Cameron-Lyons (Codex)

Diagonal character calculation on the Fermat cover, splitting the Cech
and residue quotients. A Sylvester prefix gives all geometric genera at
zero link rank. Quadratic suspensions give the other axis. Complementary
digits and the surface argument give the converse restrictions.
-/

namespace OMA.S_mo_486827
noncomputable section
open scoped Classical
open Module
variable {I : Type} [Fintype I]

theorem isolated {a w : I → ℕ} {L : ℕ} (h : dataOK a w L) : onlyVertex a := by
  intro x
  have e (i : I) : MvPolynomial.eval x (MvPolynomial.pderiv i (eqn a)) =
      (a i : ℂ) * x i ^ (a i - 1) := by
    unfold eqn
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [MvPolynomial.pderiv_X_of_ne hji]
    · simp
  constructor
  · rintro ⟨-, hg⟩
    funext i
    have hi := h.2 i
    have hn : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv := hg i
    rw [e, mul_eq_zero] at hv
    exact of_not_not fun hx => (pow_ne_zero _ hx) (hv.resolve_left hn)
  · rintro rfl
    constructor
    · unfold eqn
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        have hi := h.2 i
        simp [zero_pow (by omega : a i ≠ 0)]
    · intro i
      have hi := h.2 i
      rw [e]
      simp [zero_pow (by omega : a i - 1 ≠ 0)]

omit [Fintype I] in
theorem character {w : I → ℕ} (hw : ∀ i, 0 < w i) (v : I → ℤ) :
    invariant w v ↔ ∀ i, (w i : ℤ) ∣ v i := by
  constructor
  · intro h i
    have hr := Complex.isPrimitiveRoot_exp (w i) (hw i).ne'
    exact (hr.zpow_eq_one_iff_dvd _).mp (h i _ hr.pow_eq_one)
  · intro h i z hz
    obtain ⟨k, hk⟩ := h i
    rw [hk, zpow_mul, zpow_natCast, hz, one_zpow]

omit [Fintype I] in
theorem splitBasis {J : Type} (s : I → Set J) :
    Nonempty (((J →₀ ℂ) ⧸ (⨆ i, Finsupp.supported ℂ ℂ (s i))) ≃ₗ[ℂ]
      (↥((⋃ i, s i)ᶜ) →₀ ℂ)) := by
  rw [← Finsupp.supported_iUnion]
  have hc : IsCompl (Finsupp.supported ℂ ℂ (⋃ i, s i))
      (Finsupp.supported ℂ ℂ ((⋃ i, s i)ᶜ)) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← Finsupp.supported_inter,
      ← Finsupp.supported_union]
    rw [Set.inter_compl_self, Set.union_compl_self, Finsupp.supported_empty,
      Finsupp.supported_univ]
    exact ⟨rfl, rfl⟩
  exact ⟨(Submodule.quotientEquivOfIsCompl _ _ hc).trans (Finsupp.supportedEquivFinsupp ..)⟩

def exc (w : I → ℕ) (L : ℕ) (c : Bool) (i : I) : Set ↥(ambient w L c) :=
  {v | if c then v.val i ≤ 0 else (L : ℤ) ≤ v.val i}

def inside (w : I → ℕ) (L : ℕ) (c : Bool) : Set (I → ℤ) :=
  {v | invariant w v ∧ (∀ i, 0 < v i ∧ v i < (L : ℤ)) ∧
    if c then ∑ i, v i ≤ (L : ℤ) else (L : ℤ) ∣ ∑ i, v i}

theorem surviving [Nontrivial I] (w : I → ℕ) (L : ℕ) (c : Bool) :
    Set.BijOn Subtype.val (⋃ i, exc w L c i)ᶜ (inside w L c) := by
  refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
  · rintro ⟨v, hv⟩ hc
    cases c
    · simp only [Set.mem_compl_iff, Set.mem_iUnion, exc, Set.mem_ofPred_eq,
        Bool.false_eq_true, ↓reduceIte, not_exists, not_le] at hc
      change invariant w v ∧ (∀ i, 0 < v i) ∧ _ at hv
      exact ⟨hv.1, fun i => ⟨hv.2.1 i, hc i⟩, hv.2.2⟩
    · simp only [Set.mem_compl_iff, Set.mem_iUnion, exc, Set.mem_ofPred_eq,
        ↓reduceIte, not_exists, not_le] at hc
      change invariant w v ∧ ∑ i, v i ≤ (L : ℤ) at hv
      refine ⟨hv.1, fun i => ⟨hc i, ?_⟩, hv.2⟩
      obtain ⟨j, hj⟩ := exists_ne i
      exact lt_of_lt_of_le (Finset.single_lt_sum (f := v) hj (Finset.mem_univ _)
        (Finset.mem_univ _) (hc j) (fun k _ _ => (hc k).le)) hv.2
  · rintro v ⟨hv, hb, hd⟩
    have ha : v ∈ ambient w L c := by
      cases c
      · exact ⟨hv, fun i => (hb i).1, hd⟩
      · exact ⟨hv, hd⟩
    refine ⟨⟨v, ha⟩, ?_, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exc, Set.mem_ofPred_eq, not_exists]
    intro i
    cases c
    · exact not_le.mpr (hb i).2
    · exact not_le.mpr (hb i).1

def encode (w u : I → ℕ) (i : I) : ℤ := ↑(w i * u i)

omit [Fintype I] in
theorem enc_inj {w : I → ℕ} (hw : ∀ i, 0 < w i) :
    Function.Injective (encode w) := by
  intro u v h
  funext i
  exact Nat.eq_of_mul_eq_mul_left (hw i) (Nat.cast_injective (R := ℤ) (congrFun h i))

theorem integerSlots {a w : I → ℕ} {L : ℕ} (h : dataOK a w L) (c : Bool) :
    Set.BijOn (encode w) (digits a w L c) (inside w L c) := by
  have hw (i : I) := (h.2 i).2.1
  have e (u : I → ℕ) : ∑ i, encode w u i = (deg w u : ℤ) := by
    simp [encode, deg]
  have hb (u : I → ℕ) : box a u ↔ ∀ i, 0 < encode w u i ∧ encode w u i < (L : ℤ) := by
    unfold box
    apply forall_congr'
    intro i
    unfold encode
    rw [← (h.2 i).2.2]
    norm_cast
    simp [Nat.mul_lt_mul_left (hw i), hw i]
  have hd (u : I → ℕ) : (if c then deg w u ≤ L else L ∣ deg w u) ↔
      if c then ∑ i, encode w u i ≤ (L : ℤ) else (L : ℤ) ∣ ∑ i, encode w u i := by
    rw [e]
    cases c <;> simp [Int.natCast_dvd_natCast]
  refine ⟨?_, (enc_inj hw).injOn, ?_⟩
  · rintro u ⟨hu, he⟩
    refine ⟨(character hw _).mpr fun i => ?_, (hb u).mp hu, (hd u).mp he⟩
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  · rintro v ⟨hv, h1, h2⟩
    have hi := (character hw v).mp hv
    have hit (i : I) : ∃ n : ℕ, (↑(w i*n) : ℤ) = v i := by
      have hp := (h1 i).1
      have hi' : w i ∣ (v i).toNat := Int.natCast_dvd_natCast.mp (by
        rw [Int.toNat_of_nonneg hp.le]; exact hi i)
      obtain ⟨n, hn⟩ := hi'
      exact ⟨n, by rw [← hn, Int.toNat_of_nonneg hp.le]⟩
    choose u hu using hit
    have huv : encode w u = v := funext hu
    subst v
    exact ⟨u, ⟨(hb u).mpr h1, (hd u).mpr h2⟩, rfl⟩

theorem calculation [Nontrivial I] {a w : I → ℕ} {L : ℕ} (h : dataOK a w L) (c : Bool) :
    Nonempty ((obstruction w L c) ≃ₗ[ℂ] (↥(digits a w L c) →₀ ℂ)) := by
  obtain ⟨e⟩ := splitBasis (exc w L c)
  exact ⟨e.trans (Finsupp.domLCongr (((surviving w L c).equiv _).trans
    ((integerSlots h c).equiv _).symm))⟩

theorem fermat {a w : I → ℕ} {L : ℕ} (h : dataOK a w L) : covered a w L := by
  have hw (i : I) := (h.2 i).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold eqn
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_pow, MvPolynomial.eval_X, ← pow_mul, (h.2 i).2.2]
  · intro x
    choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (hw i)
    exact ⟨y, hy⟩
  · intro y z
    constructor
    · intro he
      have one (i : I) : ∃ ξ : ℂ, ξ ^ w i = 1 ∧ z i = ξ * y i := by
        by_cases hi : y i = 0
        · have hh := he i
          rw [hi, zero_pow (hw i).ne'] at hh
          have hz : z i = 0 := of_not_not fun hn => (pow_ne_zero _ hn) hh.symm
          exact ⟨1, by simp [hi, hz]⟩
        exact ⟨z i / y i, by rw [div_pow, ← he, div_self (pow_ne_zero _ hi)],
          (div_mul_cancel₀ _ hi).symm⟩
      choose ξ hξ hz using one
      exact ⟨ξ, hξ, hz⟩
    · rintro ⟨ξ, he, hz⟩ i
      rw [hz i, mul_pow, he i, one_mul]

theorem digitFinite (a w : I → ℕ) (L : ℕ) (c : Bool) : Finite ↥(digits a w L c) := by
  let f : ↥(digits a w L c) → ((i : I) → Fin (a i)) := fun u i =>
    ⟨u.val i, (u.property.1 i).2⟩
  refine Finite.of_injective f (fun u v h => ?_)
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

theorem dimCalculation [Nontrivial I] {a w : I → ℕ} {L : ℕ} (h : dataOK a w L) (c : Bool) :
    Module.Finite ℂ (obstruction w L c) ∧
    finrank ℂ (obstruction w L c) = Nat.card ↥(digits a w L c) := by
  obtain ⟨e⟩ := calculation h c
  let := digitFinite a w L c
  let := Fintype.ofFinite ↥(digits a w L c)
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, finrank_finsupp,
    finrank_self, Nat.mul_one, Nat.card_eq_fintype_card]⟩

theorem from_digits [Nontrivial I] {a w : I → ℕ} {L g b : ℕ} (h : dataOK a w L)
    (hg : Nat.card ↥(digits a w L true) = g)
    (hb : Nat.card ↥(digits a w L false) = b) : realizesPair a w L g b :=
  ⟨h, isolated h, (dimCalculation h true).1, (dimCalculation h false).1,
    (dimCalculation h true).2.trans hg, (dimCalculation h false).2.trans hb⟩

theorem empty_count {J : Type} {s : Set J} (he : ∀ u, u ∈ s → False) : Nat.card ↥s = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun u => he u.val u.property⟩)

theorem count_by {J U : Type} {s : Set J} (f : U → J) (hf : Function.Injective f)
    (hr : ∀ u, u ∈ s ↔ ∃ k, f k = u) : Nat.card ↥s = Nat.card U := by
  have he : s = Set.range f := Set.ext hr
  rw [he]
  exact Nat.card_congr (Equiv.ofInjective f hf).symm

section
theorem genusCriterion {a w : I → ℕ} {L : ℕ} (h : dataOK a w L) :
    Nat.card ↥(digits a w L true) = 0 ↔ L < ∑ i, w i := by
  constructor
  · intro he
    by_contra! hu
    have hx : (fun _ => 1) ∈ digits a w L true :=
      ⟨fun i => ⟨Nat.zero_lt_one, (h.2 i).1⟩, by simpa [deg] using hu⟩
    have hn := Nat.card_pos_iff.mpr
      (show Nonempty ↥(digits a w L true) ∧ _ from ⟨⟨⟨_, hx⟩⟩, digitFinite ..⟩)
    omega
  · intro he
    apply empty_count
    rintro u ⟨hb, hu⟩
    have hle : ∑ i, w i ≤ deg w u := Finset.sum_le_sum fun i _ =>
      Nat.le_mul_of_pos_right (w i) (hb i).1
    exact (not_le.mpr he) (hle.trans hu)

variable {d : ℕ}

def put (q : ℕ) (u : Fin d → ℕ) : Fin (d+1) → ℕ :=
  Fin.cons q u

theorem put_zero (q : ℕ) (u : Fin d → ℕ) : put q u 0 = q := Fin.cons_zero ..
theorem put_succ (q : ℕ) (u : Fin d → ℕ) (i : Fin d) : put q u i.succ = u i :=
  Fin.cons_succ ..

theorem splitbox (a : Fin d → ℕ) (q : ℕ) (u : Fin (d+1) → ℕ) :
    box (put q a) u ↔ (0 < u 0 ∧ u 0 < q) ∧ box a (Fin.tail u) := by
  rw [box, Fin.forall_fin_succ]
  simp only [put_zero, put_succ]
  rfl

def expand (w : Fin d → ℕ) (P q : ℕ) := put P (fun i => q * w i)

theorem expand_deg (w : Fin d → ℕ) (P q : ℕ) (u : Fin (d+1) → ℕ) :
    deg (expand w P q) u = P * u 0 + q * deg w (Fin.tail u) := by
  unfold deg expand
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [put_zero, put_succ, mul_assoc]
  rfl

theorem extOK {a w : Fin d → ℕ} {P q : ℕ} (h : dataOK a w P) (hq : 2 ≤ q) :
    dataOK (put q a) (expand w P q) (P*q) := by
  have hqp : 0 < q := by omega
  refine ⟨Nat.mul_pos h.1 hqp, ?_⟩
  rw [Fin.forall_fin_succ]
  simp only [expand, put_zero, put_succ]
  refine ⟨⟨hq, h.1, trivial⟩, fun i => ⟨(h.2 i).1, Nat.mul_pos hqp (h.2 i).2.1, ?_⟩⟩
  rw [mul_assoc, (h.2 i).2.2, mul_comm]

theorem sylvester (d : ℕ) (hd : 2 ≤ d) :
    ∃ (a w : Fin d → ℕ) (P : ℕ),
      dataOK a w P ∧ 6 ≤ P ∧ (∑ i, w i)+1 = P ∧ ∀ i, 2 ≤ w i := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨put 3 (fun _ => 2), put 2 (fun _ => 3), 6, ?_, by decide, ?_, ?_⟩
    · refine ⟨by decide, ?_⟩
      simp [Fin.forall_fin_succ, put_succ, put_zero]
    · simp [Fin.sum_univ_succ, put_succ, put_zero]
    · simp [Fin.forall_fin_succ, put_succ, put_zero]
  | succ d _ ih =>
    obtain ⟨a, w, P, h, hp, hs, hw⟩ := ih
    refine ⟨put (P+1) a, expand w P (P+1), P*(P+1), extOK h (by omega),
      by nlinarith, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [expand, put_zero, put_succ, ← Finset.mul_sum]
      nlinarith [congrArg (fun m => (P+1)*m) hs]
    · rw [Fin.forall_fin_succ]
      simp only [expand, put_zero, put_succ]
      exact ⟨by omega, fun i => (hw i).trans (Nat.le_mul_of_pos_left _ (by omega))⟩

end

section
theorem gap {w : I → ℕ} (hw : ∀ i, 2 ≤ w i)
    {u : I → ℕ} (hu : ∀ i, 0 < u i) (hne : u ≠ fun _ => 1) :
    (∑ i, w i)+2 ≤ deg w u := by
  have hx : ∃ i, u i ≠ 1 := by
    by_contra! e
    exact hne (funext e)
  obtain ⟨j, hj⟩ := hx
  calc
    _ = ∑ i, (w i + if i = j then 2 else 0) := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      by_cases hi : i = j
      · subst i
        simp only [↓reduceIte]
        have hju := hu j
        have h2 := hw j
        have h3 : 2 ≤ u j := by omega
        nlinarith [Nat.mul_le_mul_left (w j) h3]
      · simp only [if_neg hi, Nat.add_zero]
        exact Nat.le_mul_of_pos_right _ (hu i)

variable {d : ℕ} {a w : Fin d → ℕ} {P q g : ℕ}

theorem smallCount (h : dataOK a w P) (hp : 6 ≤ P) (hs : (∑ i, w i)+1 = P)
    (hw : ∀ i, 2 ≤ w i) (hq : 2 ≤ q) (hl : P*g ≤ q) (hr : q < P*(g+1)) :
    Nat.card ↥(digits (put q a) (expand w P q) (P*q) true) = g := by
  have hg : g < q := by
    have := Nat.mul_le_mul_right g hp
    omega
  let f := fun k : Fin g => put (k.val+1) (fun _ : Fin d => 1)
  have hi : Function.Injective f := by
    intro i j e
    have hh := congrFun e 0
    simp only [f, put_zero] at hh
    exact Fin.ext (by omega)
  refine (count_by f hi ?_).trans (Nat.card_fin g)
  intro u
  constructor
  · rintro ⟨hu, he⟩
    obtain ⟨hu0, hb⟩ := (splitbox _ _ _).mp hu
    change deg (expand w P q) u ≤ P*q at he
    rw [expand_deg] at he
    have ht : Fin.tail u = fun _ => 1 := by
      by_contra hn
      have hs' := gap hw (fun i => (hb i).1) hn
      have he' : q * P < q * deg w (Fin.tail u) :=
        (Nat.mul_lt_mul_left (show 0 < q by omega)).mpr (by omega)
      rw [Nat.mul_comm P q] at he
      omega
    rw [ht] at he
    have hw1 : deg w (fun _ => 1) = ∑ i, w i := by simp [deg]
    rw [hw1] at he
    have hh : P * u 0 ≤ q := by nlinarith [congrArg (fun n => q*n) hs]
    have hle : u 0 < g+1 := Nat.lt_of_mul_lt_mul_left (hh.trans_lt hr)
    refine ⟨⟨u 0-1, by omega⟩, ?_⟩
    change put (u 0 - 1 + 1) _ = _
    rw [Nat.sub_add_cancel hu0.1, ← ht]
    exact Fin.cons_self_tail u
  · rintro ⟨k, rfl⟩
    constructor
    · rw [splitbox]
      simp only [f, put_zero]
      exact ⟨⟨by omega, by omega⟩, fun i => ⟨Nat.zero_lt_one, (h.2 i).1⟩⟩
    · change deg (expand w P q) (f k) ≤ P*q
      rw [expand_deg]
      have he : Fin.tail (f k) = fun _ => 1 := funext fun i => put_succ _ _ i
      rw [he]
      simp only [deg, mul_one, f, put_zero]
      nlinarith [congrArg (fun n => q*n) hs, Nat.mul_le_mul_left P k.isLt]

theorem freeLink (hc : q.Coprime P) :
    Nat.card ↥(digits (put q a) (expand w P q) (P*q) false) = 0 := by
  apply empty_count
  rintro u ⟨hu, he⟩
  obtain ⟨hu0, -⟩ := (splitbox _ _ _).mp hu
  change P*q ∣ deg (expand w P q) u at he
  rw [expand_deg] at he
  have dvd := dvd_trans (dvd_mul_left q P) he
  have hh := (Nat.dvd_add_iff_left (dvd_mul_right q _)).mpr dvd
  exact Nat.not_dvd_of_pos_of_lt hu0.1 hu0.2 (hc.dvd_of_dvd_mul_left hh)

theorem prescribedGenus (d g : ℕ) (hd : 2 ≤ d) : attainable d g 0 := by
  obtain ⟨a, w, P, h, hp, hs, hw⟩ := sylvester d hd
  let q := P*(g+1)-1
  have he : P*(g+1) = q+1 := by unfold q; rw [Nat.mul_add]; omega
  have hc : q.Coprime P := by
    refine Nat.coprime_of_dvd' fun k _ h1 h2 => ?_
    have hh := dvd_mul_of_dvd_left h2 (g+1)
    rw [he] at hh
    exact (Nat.dvd_add_iff_right h1).mpr hh
  have hq : 2 ≤ q := by rw [Nat.mul_add] at he; omega
  have hl : P*g ≤ q := by rw [Nat.mul_add] at he; omega
  refine ⟨put q a, expand w P q, P*q, ?_⟩
  have hn : Nontrivial (Fin (d+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  exact from_digits (extOK h hq) (smallCount h hp hs hw hq hl (by omega)) (freeLink hc)

end

theorem mixedGenus (d g : ℕ) (hd : 2 ≤ d) (hg : 0 < g) :
    ∃ b : ℕ, 0 < b ∧ attainable d g b := by
  obtain ⟨a, w, P, h, hp, hs, hw⟩ := sylvester d hd
  let q := P*g
  have hq : 2 ≤ q := by unfold q; nlinarith
  let u := put g (fun _ : Fin d => 1)
  have hu : u ∈ digits (put q a) (expand w P q) (P*q) false := by
    constructor
    · rw [splitbox]
      have hqg : g < q := by unfold q; nlinarith
      exact ⟨⟨hg, hqg⟩, fun i => ⟨Nat.zero_lt_one, (h.2 i).1⟩⟩
    · change P*q ∣ deg (expand w P q) u
      rw [expand_deg]
      have he : Fin.tail u = fun _ => 1 := funext fun i => put_succ _ _ i
      rw [he]
      simp only [deg, u, mul_one, put_zero]
      apply dvd_of_eq
      unfold q
      nlinarith [congrArg (fun n => (P*g)*n) hs]
  have hn : Nontrivial (Fin (d+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  exact ⟨_, Nat.card_pos_iff.mpr ⟨⟨⟨u, hu⟩⟩, digitFinite ..⟩,
    _, _, _, from_digits (extOK h hq)
      (smallCount h hp hs hw hq le_rfl (by unfold q; rw [Nat.mul_add]; omega)) rfl⟩

def exps (n p q : ℕ) := put p (put q (fun _ : Fin n => 2))
def scales (n p c : ℕ) := put 2 (put c (fun _ : Fin n => p))
def slot (n i j : ℕ) := put i (put j (fun _ : Fin n => 1))

theorem familyOK {n p q c : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : 0 < c) (h : c*q = 2*p) :
    dataOK (exps n p q) (scales n p c) (2*p) := by
  have hp' : 0 < p := by omega
  refine ⟨by omega, ?_⟩
  simp [Fin.forall_fin_succ, exps, scales, put_zero, put_succ, hp, hq, hc, h, hp',
    Nat.mul_comm p 2]

theorem rationalFamily {n p q c : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : 0 < c) (h : c*q = 2*p) :
    Nat.card ↥(digits (exps n p q) (scales n p c) (2*p) true) = 0 := by
  apply (genusCriterion (familyOK hp hq hc h)).mpr
  unfold scales
  rw [Fin.sum_univ_succ, put_zero]
  simp only [put_succ]
  rw [Fin.sum_univ_succ]
  simp only [put_succ, put_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith

theorem slot_eq {n p q : ℕ} {u : Fin (n+2) → ℕ} :
    box (exps n p q) u ↔ ∃ i j : ℕ, 0 < i ∧ i < p ∧ 0 < j ∧ j < q ∧ slot n i j = u := by
  constructor
  · intro h
    rw [exps, splitbox, splitbox] at h
    refine ⟨u 0, Fin.tail u 0, h.1.1, h.1.2, h.2.1.1, h.2.1.2, ?_⟩
    have he : (fun _ : Fin n => 1) = Fin.tail (Fin.tail u) := by
      funext i
      have hhi : 0 < Fin.tail (Fin.tail u) i ∧ Fin.tail (Fin.tail u) i < 2 := h.2.2 i
      omega
    rw [slot, he]
    exact (congrArg (put (u 0)) (Fin.cons_self_tail (Fin.tail u))).trans (Fin.cons_self_tail u)
  · rintro ⟨i, j, hi, hi', hj, hj', rfl⟩
    rw [exps, splitbox, splitbox]
    exact ⟨⟨hi, hi'⟩, ⟨hj, hj'⟩, fun _ => ⟨Nat.zero_lt_one, Nat.lt_succ_self _⟩⟩

theorem slot_deg (n p c i j : ℕ) :
    deg (scales n p c) (slot n i j) = 2*i + c*j + n*p := by
  unfold scales slot deg
  rw [Fin.sum_univ_succ]
  simp only [put_succ, put_zero]
  rw [Fin.sum_univ_succ]
  simp only [put_succ, put_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

theorem fiberCount {n p q c : ℕ} (s : ℕ → ℕ)
    (hs : ∀ i, 0 < i → i < p →
      0 < s i ∧ s i < q ∧ ∀ j, 0 < j → j < q →
        (2*p ∣ 2*i+c*j+n*p ↔ j = s i)) :
    Nat.card ↥(digits (exps n p q) (scales n p c) (2*p) false) = p-1 := by
  let f := fun k : Fin (p-1) => slot n (k.val+1) (s (k.val+1))
  have hi : Function.Injective f := by
    intro i j e
    have hh := congrFun e 0
    simp only [f, slot, put_zero] at hh
    exact Fin.ext (by omega)
  refine (count_by f hi ?_).trans (Nat.card_fin _)
  intro u
  constructor
  · rintro ⟨hb, he⟩
    obtain ⟨i, j, hi1, hi2, hj1, hj2, rfl⟩ := slot_eq.mp hb
    change 2*p ∣ deg _ (slot n i j) at he
    rw [slot_deg, (hs i hi1 hi2).2.2 j hj1 hj2] at he
    exact ⟨⟨i-1, by omega⟩, by simp only [f, Nat.sub_add_cancel hi1, he]⟩
  · rintro ⟨k, rfl⟩
    have h : k.val+1 < p := by omega
    obtain ⟨ha, hb, he⟩ := hs _ (Nat.succ_pos _) h
    refine ⟨slot_eq.mpr ⟨_, _, Nat.succ_pos _, h, ha, hb, rfl⟩, ?_⟩
    change 2*p ∣ deg (scales n p c) (f k)
    rw [show f k = _ from rfl, slot_deg]
    exact (he _ ha hb).mpr rfl

theorem paired (p k : ℕ) :
    Nat.card ↥(digits (exps (2*k) p p) (scales (2*k) p 2) (2*p) false) = p-1 := by
  apply fiberCount (fun i => p-i)
  intro i hi hi'
  refine ⟨by omega, by omega, fun j hj hj' => ?_⟩
  have he : 2*p ∣ 2*k*p := ⟨k, by ring⟩
  rw [← Nat.dvd_add_iff_left he, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left (by decide)]
  constructor
  · intro hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : i+j ≠ 0) hd (by omega)
    omega
  · intro h
    rw [show i+j = p by omega]

theorem two_multiples {p v : ℕ} (h : 0 < v) (hb : v < 6*p) :
    (2*p ∣ v ↔ v = 2*p ∨ v = 4*p) := by
  constructor
  · rintro ⟨k, rfl⟩
    have ht : k < 3 := Nat.lt_of_mul_lt_mul_left (show 2*p*k < 2*p*3 by omega)
    have hk : k ≠ 0 := by rintro rfl; simp at h
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> omega
  · rintro (rfl|rfl)
    · exact dvd_refl _
    · exact ⟨2, by omega⟩

theorem unpaired (p k : ℕ) (hp : Odd p) :
    Nat.card ↥(digits (exps (2*k+1) p (2*p)) (scales (2*k+1) p 1) (2*p) false) = p-1 := by
  obtain ⟨m, hm⟩ := hp
  apply fiberCount (fun i => if 2*i < p then p-2*i else 3*p-2*i)
  intro i hi hi'
  refine ⟨by split <;> omega, by split <;> omega, fun j hj hj' => ?_⟩
  have he : 2*p ∣ 2*k*p := ⟨k, by ring⟩
  rw [show 2*i+1*j+(2*k+1)*p = 2*i+j+p+2*k*p by ring, ← Nat.dvd_add_iff_left he,
    two_multiples (by omega) (by omega)]
  split <;> omega

theorem oddDim (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) : attainable (2*k+1) 0 b := by
  let p := b+1
  have hp : 2 ≤ p := by omega
  refine ⟨exps (2*k) p p, scales (2*k) p 2, 2*p, ?_⟩
  exact from_digits (familyOK hp hp (by decide) rfl)
    (rationalFamily (by omega) hp hp (by decide) rfl) ((paired p k).trans (by omega))

theorem evenDim (k b : ℕ) (hk : 1 ≤ k) (hb : 0 < b) : attainable (2*k+2) 0 (2*b) := by
  let p := 2*b+1
  have hp : 2 ≤ p := by omega
  refine ⟨exps (2*k+1) p (2*p), scales (2*k+1) p 1, 2*p, ?_⟩
  exact from_digits (familyOK hp (by omega) (by decide) (one_mul _))
    (rationalFamily (by omega) hp (by omega) (by decide) (one_mul _))
    ((unpaired p k ⟨b, rfl⟩).trans (by omega))

def mirror (a u : I → ℕ) (i : I) : ℕ := a i - u i

omit [Fintype I] in
theorem mirror_box {a u : I → ℕ} (hu : box a u) : box a (mirror a u) := by
  intro i
  have h := hu i
  unfold mirror
  omega

theorem degree_pair {a w u : I → ℕ} {L : ℕ} (h : dataOK a w L) (hu : box a u) :
    deg w u + deg w (mirror a u) = Fintype.card I * L := by
  unfold deg
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : I, L := Finset.sum_congr rfl fun i _ => by
      rw [← Nat.mul_add, mirror, Nat.add_sub_of_le (hu i).2.le, (h.2 i).2.2]
    _ = _ := by simp

theorem surface {a w : I → ℕ} {L : ℕ} (hn : Fintype.card I = 3)
    (h : dataOK a w L) (hg : Nat.card ↥(digits a w L true) = 0) :
    Nat.card ↥(digits a w L false) = 0 := by
  have hr (u : I → ℕ) (hu : box a u) : L < deg w u :=
    ((genusCriterion h).mp hg).trans_le (Finset.sum_le_sum
      (fun i _ => Nat.le_mul_of_pos_right (w i) (hu i).1))
  apply empty_count
  rintro u ⟨hu, hd⟩
  change L ∣ deg w u at hd
  have he := degree_pair h hu
  rw [hn] at he
  have h1 := hr _ hu
  have h2 := hr _ (mirror_box hu)
  have hh := Nat.eq_of_dvd_of_lt_two_mul (by omega : deg w u ≠ 0) hd (by omega)
  omega

theorem parity {a w : I → ℕ} {L : ℕ} (hn : Odd (Fintype.card I)) (h : dataOK a w L) :
    Even (Nat.card ↥(digits a w L false)) := by
  let D := ↥(digits a w L false)
  have hf : Finite D := digitFinite ..
  have hdiv (u : D) : L ∣ deg w u.val := u.property.2
  let f : D → D := fun u =>
    ⟨mirror a u.val, mirror_box u.property.1, by
      change L ∣ deg w (mirror a u.val)
      rw [Nat.dvd_add_iff_right (hdiv u), degree_pair h u.property.1]
      exact dvd_mul_left _ _⟩
  have hinv : Function.Involutive f := by
    intro u
    refine Subtype.ext (funext fun i => ?_)
    change a i - (a i - u.val i) = u.val i
    have := u.property.1 i
    omega
  let p : D → Prop := fun u => deg w u.val < deg w (f u).val
  have he (u : D) : p u ↔ ¬p (f u) := by
    unfold p
    rw [hinv u]
    have hnq : deg w u.val ≠ deg w (f u).val := by
      intro hh
      have hmul : deg w u.val + deg w (f u).val = Fintype.card I * L :=
        degree_pair h u.property.1
      rw [← hh] at hmul
      obtain ⟨k, hk⟩ := hdiv u
      rw [hk] at hmul
      have hzero : (k+k)*L = Fintype.card I * L := by rw [← hmul]; ring
      have heq := Nat.eq_of_mul_eq_mul_right h.1 hzero
      obtain ⟨j, hj⟩ := hn
      omega
    omega
  let e : {u // p u} ≃ {u // ¬p u} := Equiv.subtypeEquiv (hinv.toPerm f) he
  change Even (Nat.card D)
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum, Nat.card_congr e]
  exact ⟨_, rfl⟩

theorem linkRanks (d b : ℕ) (hd : 2 ≤ d) :
    attainable d 0 b ↔ b = 0 ∨ 3 ≤ d ∧ (Odd d ∨ Even b) := by
  constructor
  · rintro ⟨a, w, L, h, -, -, -, hg, hb⟩
    have hn : Nontrivial (Fin (d+1)) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    have hg' := (dimCalculation h true).2.symm.trans hg
    have hb' := (dimCalculation h false).2.symm.trans hb
    by_cases ht : d = 2
    · exact Or.inl (hb'.symm.trans (surface (by simp [ht]) h hg'))
    refine Or.inr ⟨by omega, ?_⟩
    rcases Nat.even_or_odd d with he|ho
    · rw [← hb']
      apply Or.inr
      apply parity _ h
      rw [Fintype.card_fin]
      obtain ⟨k, hk⟩ := he
      exact ⟨k, by omega⟩
    · exact Or.inl ho
  · rintro (rfl|⟨hd', hs⟩)
    · exact prescribedGenus d 0 hd
    by_cases h : b = 0
    · rw [h]; exact prescribedGenus d 0 hd
    rcases Nat.even_or_odd d with he|ho
    · obtain ⟨m, hm⟩ := hs.resolve_left (Nat.not_odd_iff_even.mpr he)
      obtain ⟨k, hk⟩ := he
      rw [show d = 2*(k-1)+2 by omega, show b = 2*m by omega]
      exact evenDim _ _ (by omega) (by omega)
    · obtain ⟨k, hk⟩ := ho
      rw [hk]
      exact oddDim _ _ (by omega) (by omega)

theorem cover_change [Nontrivial I] {a w t : I → ℕ} {L M : ℕ}
    (h : dataOK a w L) (k : dataOK a t M) (c : Bool) :
    Nonempty (obstruction w L c ≃ₗ[ℂ] obstruction t M c) := by
  have mult (u : I → ℕ) : M * deg w u = L * deg t u := by
    unfold deg
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (h.2 i).2.2, ← (k.2 i).2.2]
    ring
  have change_d : digits a w L c = digits a t M c := by
    ext u
    simp only [digits, Set.mem_ofPred_eq]
    apply and_congr_right'
    cases c
    · change (L ∣ deg w u ↔ M ∣ deg t u)
      rw [← Nat.mul_dvd_mul_iff_left k.1, mult u, Nat.mul_comm M L,
        Nat.mul_dvd_mul_iff_left h.1]
    · change (deg w u ≤ L ↔ deg t u ≤ M)
      rw [← Nat.mul_le_mul_left_iff k.1, mult u, Nat.mul_comm M L,
        Nat.mul_le_mul_left_iff h.1]
  obtain ⟨e⟩ := calculation h c
  obtain ⟨f⟩ := calculation k c
  rw [change_d] at e
  exact ⟨e.trans f.symm⟩

theorem consequences (d : ℕ) (hd : 2 ≤ d) :
    attainable d 0 0 ∧ (∀ g, 0 < g → attainable d g 0 ∧
      ∃ b, 0 < b ∧ attainable d g b) ∧ ((∃ b, 0 < b ∧ attainable d 0 b) ↔ 3 ≤ d) := by
  refine ⟨prescribedGenus d 0 hd, fun g hg =>
    ⟨prescribedGenus d g hd, mixedGenus d g hd hg⟩, ?_⟩
  constructor
  · rintro ⟨b, hb, he⟩
    exact (((linkRanks d b hd).mp he).resolve_left hb.ne').1
  · intro h
    exact ⟨2, by decide, (linkRanks d 2 hd).mpr (Or.inr ⟨h, Or.inr ⟨1, rfl⟩⟩)⟩

theorem singularities_and_links :
    (∀ {J : Type} [Fintype J] [Nontrivial J] (a w : J → ℕ) (L : ℕ),
      dataOK a w L →
      onlyVertex a ∧ covered a w L ∧
      (∀ c, Nonempty ((obstruction w L c) ≃ₗ[ℂ] (↥(digits a w L c) →₀ ℂ)) ∧
        Module.Finite ℂ (obstruction w L c) ∧
        finrank ℂ (obstruction w L c) = Nat.card ↥(digits a w L c)) ∧
      (finrank ℂ (obstruction w L true) = 0 ↔ L < ∑ i, w i) ∧
      (∀ t M, dataOK a t M → ∀ c, Nonempty (obstruction w L c ≃ₗ[ℂ] obstruction t M c))) ∧
    (∀ d : ℕ, 2 ≤ d →
      attainable d 0 0 ∧ (∀ g, 0 < g → attainable d g 0 ∧
        ∃ b, 0 < b ∧ attainable d g b) ∧ ((∃ b, 0 < b ∧ attainable d 0 b) ↔ 3 ≤ d)) ∧
    (∀ d b : ℕ, 2 ≤ d → (attainable d 0 b ↔ b = 0 ∨ 3 ≤ d ∧ (Odd d ∨ Even b))) := by
  refine ⟨?_, consequences, linkRanks⟩
  intro J _ _ a w L h
  exact ⟨isolated h, fermat h, fun c => ⟨calculation h c, dimCalculation h c⟩,
    (congrArg (· = 0) (dimCalculation h true).2).to_iff.trans (genusCriterion h),
    fun _ _ k => cover_change h k⟩

end
end OMA.S_mo_486827

open OMA.S_mo_486827

theorem OMA.solution : type_of% @OMA.S_mo_486827.main := by
  exact singularities_and_links
