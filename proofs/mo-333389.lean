import OMAStatements.S_mo_333389

/-!
# Proof for Problem mo-333389
-/

namespace OMA.P_mo_333389

open OMA.S_mo_333389

private lemma finSum_eq_zero (D : IntDomain) (f : Nat → D.carrier) :
    ∀ n : Nat, (∀ i : Nat, i < n → f i = D.zero) → finSum D f n = D.zero
  | 0, _ => rfl
  | n + 1, h => by
      change D.add (finSum D f n) (f n) = D.zero
      rw [finSum_eq_zero D f n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
          h n (Nat.lt_succ_self n), D.zero_add]

private lemma finSum_congr (D : IntDomain) (f g : Nat → D.carrier) :
    ∀ n : Nat, (∀ i : Nat, i < n → f i = g i) → finSum D f n = finSum D g n
  | 0, _ => rfl
  | n + 1, h => by
      change D.add (finSum D f n) (f n) = D.add (finSum D g n) (g n)
      rw [finSum_congr D f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma finSum_eq_single (D : IntDomain) (f : Nat → D.carrier) (j : Nat) :
    ∀ n : Nat, j < n → (∀ i : Nat, i < n → i ≠ j → f i = D.zero) → finSum D f n = f j
  | 0, hj, _ => False.elim (Nat.not_lt_zero j hj)
  | n + 1, hj, h => by
      change D.add (finSum D f n) (f n) = f j
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt =>
        have hne : n ≠ j := Nat.ne_of_gt hlt
        rw [finSum_eq_single D f j n hlt (fun i hi hij => h i (Nat.lt_succ_of_lt hi) hij),
            h n (Nat.lt_succ_self n) hne, D.add_zero]
      | inr heq =>
        subst heq
        rw [finSum_eq_zero D f j (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
            D.zero_add]

private lemma find_top_deg_aux (D : IntDomain) (c : Nat → D.carrier) :
    ∀ n : Nat,
      (∀ i : Nat, i ≤ n → c i = D.zero) ∨
      (∃ d : Nat, d ≤ n ∧ c d ≠ D.zero ∧ ∀ i : Nat, d < i → i ≤ n → c i = D.zero)
  | 0 => by
      cases D.decZero (c 0) with
      | isTrue h0 =>
        left
        intro i hi
        have : i = 0 := Nat.le_zero.mp hi
        subst this
        exact h0
      | isFalse h0 =>
        right
        exact ⟨0, Nat.le_refl 0, h0, fun i hi1 hi2 => False.elim (by omega)⟩
  | n + 1 => by
      cases D.decZero (c (n + 1)) with
      | isTrue htop =>
        cases find_top_deg_aux D c n with
        | inl hall =>
          left
          intro i hi
          cases Nat.lt_or_eq_of_le hi with
          | inl hlt => exact hall i (Nat.le_of_lt_succ hlt)
          | inr heq => subst heq; exact htop
        | inr hex =>
          right
          rcases hex with ⟨d, hdn, hcd, hgt⟩
          refine ⟨d, Nat.le_succ_of_le hdn, hcd, ?_⟩
          intro i hdi hin
          cases Nat.lt_or_eq_of_le hin with
          | inl hlt => exact hgt i hdi (Nat.le_of_lt_succ hlt)
          | inr heq => subst heq; exact htop
      | isFalse htop =>
        right
        exact ⟨n + 1, Nat.le_refl (n + 1), htop, fun i hi1 hi2 => False.elim (by omega)⟩

private lemma poly_top_deg (D : IntDomain) (p : Poly D) :
    (∀ i : Nat, p.coeff i = D.zero) ∨
    (∃ d : Nat, p.coeff d ≠ D.zero ∧ ∀ i : Nat, d < i → p.coeff i = D.zero) := by
  cases find_top_deg_aux D p.coeff p.bound with
  | inl hall =>
    left
    intro i
    cases Nat.lt_or_ge p.bound i with
    | inl hgt => exact p.coeff_gt i hgt
    | inr hle => exact hall i hle
  | inr hex =>
    right
    rcases hex with ⟨d, hdb, hcd, hgt⟩
    refine ⟨d, hcd, ?_⟩
    intro i hdi
    cases Nat.lt_or_ge p.bound i with
    | inl hbi => exact p.coeff_gt i hbi
    | inr hle => exact hgt i hdi hle

private lemma polyUnit_is_const (D : IntDomain) (u : Poly D) (hu : IsPolyUnit D u) :
    u.coeff 0 ≠ D.zero ∧ ∀ i : Nat, 0 < i → u.coeff i = D.zero := by
  rcases hu with ⟨v, huv⟩
  have hu_nz : ∃ d : Nat, u.coeff d ≠ D.zero ∧ ∀ i : Nat, d < i → u.coeff i = D.zero := by
    cases poly_top_deg D u with
    | inr hex => exact hex
    | inl hall =>
      have h0 : (polyMul D u v).coeff 0 = D.zero := by
        change D.add D.zero (D.mul (u.coeff 0) (v.coeff 0)) = D.zero
        rw [hall 0, D.zero_mul, D.zero_add]
      have h1 : (polyMul D u v).coeff 0 = D.one := huv 0
      exact False.elim (D.one_ne_zero (h1.symm.trans h0))
  have hv_nz : ∃ e : Nat, v.coeff e ≠ D.zero ∧ ∀ j : Nat, e < j → v.coeff j = D.zero := by
    cases poly_top_deg D v with
    | inr hex => exact hex
    | inl hall =>
      have h0 : (polyMul D u v).coeff 0 = D.zero := by
        change D.add D.zero (D.mul (u.coeff 0) (v.coeff 0)) = D.zero
        rw [hall 0, D.mul_zero, D.zero_add]
      have h1 : (polyMul D u v).coeff 0 = D.one := huv 0
      exact False.elim (D.one_ne_zero (h1.symm.trans h0))
  rcases hu_nz with ⟨d, hud, hugt⟩
  rcases hv_nz with ⟨e, hve, hvgt⟩
  have hlead : (polyMul D u v).coeff (d + e) = D.mul (u.coeff d) (v.coeff e) := by
    change finSum D (fun i => D.mul (u.coeff i) (v.coeff (d + e - i))) (d + e + 1) =
      D.mul (u.coeff d) (v.coeff e)
    have hsingle := finSum_eq_single D (fun i => D.mul (u.coeff i) (v.coeff (d + e - i))) d
      (d + e + 1) (by omega) (fun i hi hid => by
        cases Nat.lt_or_ge d i with
        | inl hgt => rw [hugt i hgt, D.zero_mul]
        | inr hle =>
          have hlt : i < d := Nat.lt_of_le_of_ne hle hid
          have hje : e < d + e - i := by omega
          rw [hvgt (d + e - i) hje, D.mul_zero])
    rw [hsingle, Nat.add_sub_cancel_left]
  have hlead_nz : (polyMul D u v).coeff (d + e) ≠ D.zero := by
    rw [hlead]
    intro hmul
    cases D.mul_eq_zero (u.coeff d) (v.coeff e) hmul with
    | inl h => exact hud h
    | inr h => exact hve h
  have hde0 : d + e = 0 := by
    cases hde : d + e with
    | zero => rfl
    | succ m =>
      have h1 : (polyMul D u v).coeff (m + 1) = D.zero := huv (m + 1)
      rw [hde] at hlead_nz
      exact False.elim (hlead_nz h1)
  have hd0 : d = 0 := by omega
  subst hd0
  exact ⟨hud, hugt⟩

private lemma polyMul_congr (D : IntDomain) {p1 p2 q1 q2 : Poly D}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (polyMul D p1 q1) (polyMul D p2 q2) := by
  intro k
  change finSum D (fun i => D.mul (p1.coeff i) (q1.coeff (k - i))) (k + 1) =
    finSum D (fun i => D.mul (p2.coeff i) (q2.coeff (k - i))) (k + 1)
  exact finSum_congr D _ _ (k + 1) (fun i _ => by rw [hp i, hq (k - i)])

private lemma polyMul_const (D : IntDomain) (a b : D.carrier) :
    PolyEq (polyMul D (polyConst D a) (polyConst D b)) (polyConst D (D.mul a b)) := by
  intro k
  cases k with
  | zero =>
    change D.add D.zero (D.mul a b) = D.mul a b
    exact D.zero_add (D.mul a b)
  | succ m =>
    change finSum D (fun i => D.mul ((polyConst D a).coeff i) ((polyConst D b).coeff (m + 1 - i)))
      (m + 2) = D.zero
    apply finSum_eq_zero
    intro i _
    cases i with
    | zero =>
      change D.mul a ((polyConst D b).coeff (m + 1)) = D.zero
      exact D.mul_zero a
    | succ j =>
      change D.mul D.zero ((polyConst D b).coeff (m + 1 - (j + 1))) = D.zero
      exact D.zero_mul _

private lemma polyPow_const (D : IntDomain) (r : D.carrier) :
    ∀ n : Nat, PolyEq (polyPow D (polyConst D r) n) (polyConst D (domPow D r n))
  | 0 => fun _ => rfl
  | n + 1 => by
      intro k
      have h1 := polyMul_congr D (p1 := polyConst D r) (p2 := polyConst D r)
        (fun _ => rfl) (polyPow_const D r n) k
      have h2 := polyMul_const D r (domPow D r n) k
      exact h1.trans h2

private lemma deg_grpPow (L : Grp) (degL : GradedUnitGrp L) (v : L.carrier) :
    ∀ n : Nat, degL.deg (grpPow L v n) = (n : Int) * degL.deg v
  | 0 => by
      change degL.deg L.one = (0 : Int) * degL.deg v
      rw [degL.deg_one, Int.zero_mul]
  | n + 1 => by
      change degL.deg (L.mul v (grpPow L v n)) = ((n + 1 : Nat) : Int) * degL.deg v
      rw [degL.deg_mul, deg_grpPow L degL v n]
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]

end OMA.P_mo_333389

theorem OMA.solution : type_of% @OMA.S_mo_333389.main := by
  open OMA.S_mo_333389 OMA.P_mo_333389 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G H Q X P f
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨fl, hfl⟩
        exact ⟨fun x => ⟨fl x, hfl x⟩⟩
      · rintro ⟨s⟩
        exact ⟨fun x => (s x).val, fun x => (s x).property⟩
    · intro f1 f2 hf1 hf2 x
      have hpi : P.pi (f1 x) = P.pi (f2 x) := (hf1 x).trans (hf2 x).symm
      rcases (P.pi_eq_iff (f1 x) (f2 x)).mp hpi with ⟨h, hh⟩
      refine ⟨h, hh, ?_⟩
      intro h' hh'
      have hmul : G.mul (f1 x) (P.incl h') = G.mul (f1 x) (P.incl h) := hh'.trans hh.symm
      have hcancel : P.incl h' = P.incl h := by
        have h1 := congrArg (fun z => G.mul (G.inv (f1 x)) z) hmul
        rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
        exact h1
      exact P.incl_inj h' h hcancel
  · intro A B C E hA hC b
    have hqb : E.q b = C.pt := hC (E.q b)
    rcases E.exact b hqb with ⟨a, ha⟩
    rw [← ha, hA a, E.iota_pt]
  · exact polyUnit_is_const
  · intro D n hfield hroot u hu
    rcases polyUnit_is_const D u hu with ⟨hu0, hugt⟩
    rcases hroot (u.coeff 0) hu0 with ⟨r, hr⟩
    cases n with
    | zero =>
      refine ⟨polyConst D D.one, ?_, ?_⟩
      · exact ⟨polyConst D D.one, fun k => by
          rw [polyMul_const D D.one D.one k, D.one_mul]⟩
      · intro k
        cases k with
        | zero => exact hr
        | succ m => exact (hugt (m + 1) (Nat.succ_pos m)).symm
    | succ m =>
      have hr_nz : r ≠ D.zero := by
        intro hr0
        have hpow0 : domPow D r (m + 1) = D.zero := by
          change D.mul r (domPow D r m) = D.zero
          rw [hr0, D.zero_mul]
        exact hu0 (hr.symm.trans hpow0)
      rcases hfield r hr_nz with ⟨r_inv, hrinv⟩
      refine ⟨polyConst D r, ?_, ?_⟩
      · exact ⟨polyConst D r_inv, fun k => by
          rw [polyMul_const D r r_inv k, hrinv]⟩
      · intro k
        rw [polyPow_const D r (m + 1) k, hr]
        cases k with
        | zero => rfl
        | succ j => exact (hugt (j + 1) (Nat.succ_pos j)).symm
  · intro L degL t ht n hn
    rintro ⟨v, hv⟩
    have hdeg : (n : Int) * degL.deg v = 1 := by
      have h1 := congrArg degL.deg hv
      rw [deg_grpPow L degL v n, ht] at h1
      exact h1
    have hdv := Int.lt_trichotomy (degL.deg v) 0
    cases hdv with
    | inl hneg =>
      have hle : degL.deg v ≤ -1 := by omega
      have hprod : (n : Int) * degL.deg v ≤ (n : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    | inr hrest =>
      cases hrest with
      | inl hzero =>
        rw [hzero, Int.mul_zero] at hdeg
        omega
      | inr hpos =>
        have hge : 1 ≤ degL.deg v := by omega
        have hprod : (n : Int) * 1 ≤ (n : Int) * degL.deg v :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega
