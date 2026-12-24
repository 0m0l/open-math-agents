import OMAStatements.S_mo_338905
import Mathlib

-- Problem: mo-338905
-- Upstream: https://mathoverflow.net/questions/338905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_338905

open OMA.S_mo_338905 Equiv Equiv.Perm
open scoped BigOperators

private theorem sameCycle_le {α : Type*} [Finite α] (p : Perm α)
    (R : Setoid α) (h : ∀ x, R.r x (p x)) {a b : α} (hab : p.SameCycle a b) :
    R.r a b := by
  obtain ⟨k, -, rfl⟩ := hab.exists_pow_eq'
  clear hab
  induction k with
  | zero => exact R.iseqv.refl a
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact R.iseqv.trans ih (h _)

private noncomputable def cyc {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  Nat.card (Quotient ((SameCycle.setoid p)))

private theorem cyc_le {n : ℕ} (p : Perm (Fin n)) : cyc p ≤ n := by
  simpa [cyc] using Nat.card_le_card_of_surjective
    (Quotient.mk (SameCycle.setoid p)) Quotient.mk_surjective

private theorem cyc_noFixed {n : ℕ} (p : Perm (Fin n))
    (h : ∀ x, p x ≠ x) : 2 * cyc p ≤ n := by
  classical
  let Q := Quotient (SameCycle.setoid p)
  let _ : Fintype Q := Fintype.ofFinite Q
  let f : Fin n → Q := Quotient.mk _
  have hs : n = ∑ q : Q, Nat.card {x // f x = q} := by
    rw [← Nat.card_sigma]
    simpa using (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
  have hb (q : Q) : 2 ≤ Nat.card {x // f x = q} := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    let a : {i // f i = f x} := ⟨x, rfl⟩
    let b : {i // f i = f x} := ⟨p x, Quotient.sound (show p.SameCycle (p x) x from (SameCycle.rfl.apply_right).symm)⟩
    let _ : Fintype {i // f i = f x} := Fintype.ofFinite _
    let _ : Nontrivial {i // f i = f x} := ⟨⟨a, b, fun e => h x (congrArg Subtype.val e).symm⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  calc
    2 * cyc p = ∑ _ : Q, 2 := by simp [cyc, Q, Nat.card_eq_fintype_card, mul_comm]
    _ ≤ ∑ q : Q, Nat.card {x // f x = q} := Finset.sum_le_sum fun q _ => hb q
    _ = n := hs.symm

private theorem cyc_conj {n : ℕ} (p g : Perm (Fin n)) :
    cyc (g * p * g⁻¹) = cyc p := by
  symm
  exact Nat.card_congr (Quotient.congr (ra := SameCycle.setoid p) (rb := SameCycle.setoid (g * p * g⁻¹)) g fun a b => by
    change p.SameCycle a b ↔ (g * p * g⁻¹).SameCycle (g a) (g b)
    simp [sameCycle_conj])

private theorem geo_cyc {n : ℕ} (p : Perm (Fin (n+1))) :
    IsGeodesic p ↔ cyc p + cyc (p⁻¹ * finRotate (n+1)) = n+2 := by
  unfold IsGeodesic transpositionLength
  have h₁ := cyc_le p
  have h₂ := cyc_le (p⁻¹ * finRotate (n+1))
  change n+1 - cyc p + (n+1 - cyc (p⁻¹ * finRotate (n+1))) = n+1-1 ↔ _
  omega

private abbrev ins {n : ℕ} (q : Fin (n+1)) (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  decomposeFin.symm (q, p)

private theorem ins_succ {n : ℕ} (q : Fin (n+1)) (p : Perm (Fin n)) (x : Fin n) :
    ins q p x.succ = if (p x).succ = q then 0 else (p x).succ := by
  rw [decomposeFin_symm_apply_succ, swap_apply_def]
  simp [Fin.succ_ne_zero]

private theorem ins_cycle_step {n : ℕ} (q : Fin (n+1)) (p : Perm (Fin n)) (x : Fin n) :
    (ins q p).SameCycle x.succ (p x).succ := by
  have h : (ins q p).SameCycle x.succ (ins q p x.succ) := SameCycle.rfl.apply_right
  rw [ins_succ] at h
  split_ifs at h with e
  · have hh := (show (ins q p).SameCycle x.succ 0 from h).apply_right
    simpa [e, decomposeFin_symm_apply_zero] using hh
  · exact h

private theorem ins_cycle_succ {n : ℕ} (q : Fin (n+1)) (p : Perm (Fin n)) (x y : Fin n) :
    (ins q p).SameCycle x.succ y.succ ↔ p.SameCycle x y := by
  constructor
  · let f : Fin (n+1) → Option (Quotient (SameCycle.setoid p)) :=
      Fin.cases (Fin.cases none (fun z => some (Quotient.mk _ z)) q)
        (fun z => some (Quotient.mk _ z))
    intro h
    have he : ∀ a, f a = f (ins q p a) := by
      intro a
      refine Fin.cases ?_ (fun z => ?_) a
      · rw [decomposeFin_symm_apply_zero]
        cases q using Fin.cases <;> simp [f]
      · rw [ins_succ]
        have H : Quotient.mk (SameCycle.setoid p) z = Quotient.mk (SameCycle.setoid p) (p z) :=
          Quotient.sound SameCycle.rfl.apply_right
        split_ifs with e
        · subst q
          exact congrArg some H
        · exact congrArg some H
    have := sameCycle_le (ins q p) (Setoid.ker f) he h
    exact Quotient.exact (Option.some.inj this)
  · intro h
    let R : Setoid (Fin n) := Setoid.comap Fin.succ (SameCycle.setoid (ins q p))
    exact sameCycle_le p R (ins_cycle_step q p) h

private theorem ins_cycle_zero {n : ℕ} (q : Fin n) (p : Perm (Fin n)) (a : Fin (n+1)) :
    (ins q.succ p).SameCycle 0 a ↔ (ins q.succ p).SameCycle q.succ a := by
  have he : (ins q.succ p).SameCycle 0 q.succ := by
    simpa using (SameCycle.rfl.apply_right : (ins q.succ p).SameCycle 0 (ins q.succ p 0))
  exact ⟨he.symm.trans, he.trans⟩

private theorem cyc_ins {n : ℕ} (q : Fin (n+1)) (p : Perm (Fin n)) :
    cyc (ins q p) = cyc p + if q = 0 then 1 else 0 := by
  classical
  refine Fin.cases ?_ (fun k => ?_) q
  · have hfix : ins (0 : Fin (n+1)) p 0 = 0 := by simp
    let f : Fin (n+1) → Option (Quotient (SameCycle.setoid p)) :=
      Fin.cases none (fun z => some (Quotient.mk _ z))
    have he : (SameCycle.setoid (ins 0 p)) = Setoid.ker f := by
      apply Setoid.ext
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · exact ⟨fun _ => rfl, fun _ => SameCycle.rfl⟩
      · exact ⟨fun h => (Fin.succ_ne_zero j (h.eq_of_left hfix).symm).elim, fun h => by cases h⟩
      · exact ⟨fun h => (Fin.succ_ne_zero i (h.eq_of_right hfix)).elim, fun h => by cases h⟩
      · exact (ins_cycle_succ 0 p i j).trans ⟨fun h => congrArg some (Quotient.sound h),
          fun h => Quotient.exact (Option.some.inj h)⟩
    have hf : Function.Surjective f := by
      intro a
      cases a with
      | none => exact ⟨0, rfl⟩
      | some a => obtain ⟨a, rfl⟩ := Quotient.mk_surjective a; exact ⟨a.succ, rfl⟩
    unfold cyc
    rw [he, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)]
    let _ : Fintype (Quotient (SameCycle.setoid p)) := Fintype.ofFinite _
    simp [Nat.card_eq_fintype_card]
  · let f : Fin (n+1) → Quotient (SameCycle.setoid p) :=
      Fin.cases (Quotient.mk _ k) (Quotient.mk _)
    have he : (SameCycle.setoid (ins k.succ p)) = Setoid.ker f := by
      apply Setoid.ext
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · exact ⟨fun _ => rfl, fun _ => SameCycle.rfl⟩
      · change (ins k.succ p).SameCycle 0 j.succ ↔ Quotient.mk (SameCycle.setoid p) k = Quotient.mk _ j
        exact (ins_cycle_zero k p j.succ).trans ((ins_cycle_succ k.succ p k j).trans ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩)
      · change (ins k.succ p).SameCycle i.succ 0 ↔ Quotient.mk (SameCycle.setoid p) i = Quotient.mk _ k
        rw [sameCycle_comm, eq_comm]
        exact (ins_cycle_zero k p i.succ).trans ((ins_cycle_succ k.succ p k i).trans ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩)
      · change (ins k.succ p).SameCycle i.succ j.succ ↔ Quotient.mk (SameCycle.setoid p) i = Quotient.mk _ j
        exact (ins_cycle_succ k.succ p i j).trans ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
    have hf : Function.Surjective f := by
      intro a
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
      exact ⟨a.succ, rfl⟩
    unfold cyc
    rw [he, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)]
    simp


private def arc {n : ℕ} (a b c : Fin n) : Prop :=
  (a < c ∧ c < b) ∨ (b ≤ a ∧ (a < c ∨ c < b))

private def ordered {n : ℕ} (p : Perm (Fin n)) : Prop :=
  ∀ a c, p.SameCycle a c → ¬ arc a (p a) c

private theorem arc_rot {n : ℕ} (a b c : Fin (n+1)) :
    arc (finRotate (n+1) a) (finRotate (n+1) b) (finRotate (n+1) c) ↔ arc a b c := by
  simp only [arc, Fin.lt_def, Fin.le_iff_val_le_val, coe_finRotate]
  have he : ∀ x : Fin (n+1), x = Fin.last n ↔ x.val = n := fun x => by
    simp [Fin.ext_iff]
  simp only [he]
  split_ifs <;> omega

private theorem arc_rot_pow {n : ℕ} (k : ℕ) (a b c : Fin (n+1)) :
    arc ((finRotate (n+1) ^ k) a) ((finRotate (n+1) ^ k) b)
      ((finRotate (n+1) ^ k) c) ↔ arc a b c := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ', mul_apply, arc_rot] using ih

private theorem nc_arc {n : ℕ} (P : Setoid (Fin n)) :
    IsNoncrossing P ↔ ∀ a b c d, a ≠ c → b ≠ d → arc a c b → arc c a d →
      P.r a c → P.r b d → P.r a b := by
  constructor
  · intro h a b c d hac hbd hab hcd hc hd
    have ht : a < b ∧ b < c ∧ c < d ∨ b < c ∧ c < d ∧ d < a ∨
        c < d ∧ d < a ∧ a < b ∨ d < a ∧ a < b ∧ b < c := by
      simp only [arc, Fin.lt_def, Fin.le_iff_val_le_val] at *
      omega
    rcases ht with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · exact h a b c d h₁ h₂ h₃ hc hd
    · exact P.iseqv.symm (P.iseqv.trans (h b c d a h₁ h₂ h₃ hd (P.iseqv.symm hc)) (P.iseqv.symm hc))
    · exact P.iseqv.trans hc (P.iseqv.trans (h c d a b h₁ h₂ h₃ (P.iseqv.symm hc) (P.iseqv.symm hd)) (P.iseqv.symm hd))
    · exact P.iseqv.trans (P.iseqv.symm (h d a b c h₁ h₂ h₃ (P.iseqv.symm hd) hc)) (P.iseqv.symm hd)
  · intro h a b c d ha hb hc
    exact h a b c d (ne_of_lt (ha.trans hb)) (ne_of_lt (hb.trans hc)) (Or.inl ⟨ha,hb⟩)
      (Or.inr ⟨(ha.trans hb).le, Or.inl hc⟩)

private theorem nc_comap_rot {n : ℕ} (k : ℕ) (P : Setoid (Fin (n+1))) :
    IsNoncrossing (Setoid.comap (finRotate (n+1) ^ k) P) ↔ IsNoncrossing P := by
  rw [nc_arc, nc_arc]
  let g := finRotate (n+1) ^ k
  constructor
  · intro h a b c d hac hbd hab hcd hc hd
    obtain ⟨a, rfl⟩ := g.surjective a
    obtain ⟨b, rfl⟩ := g.surjective b
    obtain ⟨c, rfl⟩ := g.surjective c
    obtain ⟨d, rfl⟩ := g.surjective d
    exact h a b c d (fun e => hac (congrArg g e)) (fun e => hbd (congrArg g e))
      ((arc_rot_pow k a c b).mp hab) ((arc_rot_pow k c a d).mp hcd) hc hd
  · intro h a b c d hac hbd hab hcd hc hd
    exact h (g a) (g b) (g c) (g d) (g.injective.ne hac) (g.injective.ne hbd)
      ((arc_rot_pow k a c b).mpr hab) ((arc_rot_pow k c a d).mpr hcd) hc hd

private theorem conj_geo {n : ℕ} (p : Perm (Fin (n+1))) (k : ℕ) :
    IsGeodesic ((finRotate (n+1) ^ k) * p * (finRotate (n+1) ^ k)⁻¹) ↔ IsGeodesic p := by
  let g := finRotate (n+1) ^ k
  have hc : Commute g (finRotate (n+1)) := (Commute.refl _).pow_left _
  have hh : (g * p * g⁻¹)⁻¹ * finRotate (n+1) = g * (p⁻¹ * finRotate (n+1)) * g⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hc.inv_left.eq]
  change IsGeodesic (g*p*g⁻¹) ↔ _
  rw [geo_cyc, geo_cyc, hh, cyc_conj, cyc_conj]

private theorem conj_ord {n : ℕ} (p : Perm (Fin (n+1))) (k : ℕ) :
    ordered ((finRotate (n+1) ^ k) * p * (finRotate (n+1) ^ k)⁻¹) ↔ ordered p := by
  let g := finRotate (n+1) ^ k
  change ordered (g*p*g⁻¹) ↔ _
  unfold ordered
  constructor
  · intro h a c hc
    have H := h (g a) (g c) (by simpa [sameCycle_conj] using hc)
    simpa only [mul_apply, Perm.inv_def, symm_apply_apply, g, arc_rot_pow] using H
  · intro h a c hc
    obtain ⟨a, rfl⟩ := g.surjective a
    obtain ⟨c, rfl⟩ := g.surjective c
    have H := h a c (by simpa [sameCycle_conj] using hc)
    simpa only [mul_apply, Perm.inv_def, symm_apply_apply, g, arc_rot_pow] using H

private theorem conj_nc {n : ℕ} (p : Perm (Fin (n+1))) (k : ℕ) :
    IsNoncrossing (SameCycle.setoid ((finRotate (n+1) ^ k) * p * (finRotate (n+1) ^ k)⁻¹)) ↔
      IsNoncrossing (SameCycle.setoid p) := by
  let g := finRotate (n+1) ^ k
  have he : Setoid.comap g (SameCycle.setoid (g*p*g⁻¹)) = SameCycle.setoid p := by
    apply Setoid.ext
    intro a b
    change (g*p*g⁻¹).SameCycle (g a) (g b) ↔ p.SameCycle a b
    simp [sameCycle_conj]
  rw [← he]
  exact (nc_comap_rot k _).symm

private theorem ord_unique {n : ℕ} {p q : Perm (Fin n)} (hp : ordered p) (hq : ordered q)
    (h : SameCycle.setoid p = SameCycle.setoid q) : p = q := by
  ext a
  by_contra hn
  have he (b : Fin n) : p.SameCycle a b ↔ q.SameCycle a b :=
    Iff.of_eq (congrArg (fun R : Setoid (Fin n) => R.r a b) h)
  have h₁ := hp a (q a) ((he _).mpr SameCycle.rfl.apply_right)
  have h₂ := hq a (p a) ((he _).mp SameCycle.rfl.apply_right)
  simp only [arc, Fin.lt_def, Fin.le_iff_val_le_val] at *
  omega

private theorem arc_succ {n : ℕ} (a b c : Fin n) :
    arc a.succ b.succ c.succ ↔ arc a b c := by
  simp [arc]

private theorem ins_ord_zero {n : ℕ} (p : Perm (Fin n)) :
    ordered (ins 0 p) ↔ ordered p := by
  have hz : ins (0 : Fin (n+1)) p 0 = 0 := by simp
  have hs (a : Fin n) : ins (0 : Fin (n+1)) p a.succ = (p a).succ := by
    simp
  constructor
  · intro h a c hac
    simpa [hs, arc_succ] using h a.succ c.succ ((ins_cycle_succ 0 p a c).mpr hac)
  · intro h a c hac
    revert hac
    refine Fin.cases ?_ (fun i => ?_) a
    · intro hc
      have : c = 0 := (hc.eq_of_left hz).symm
      subst c
      simp [hz, arc]
    · refine Fin.cases ?_ (fun j => ?_) c
      · intro hc
        exact (Fin.succ_ne_zero i (hc.eq_of_right hz)).elim
      · intro hc
        simpa [hs, arc_succ] using h i j ((ins_cycle_succ 0 p i j).mp hc)

private theorem ins_ord_one {n : ℕ} (p : Perm (Fin (n+1))) :
    ordered (ins 1 p) ↔ ordered p := by
  have hh (a c : Fin (n+1)) :
      arc a.succ (ins 1 p a.succ) c.succ ↔ arc a (p a) c := by
    rw [ins_succ]
    split_ifs with e
    · rw [← Fin.succ_zero_eq_one, Fin.succ_inj] at e
      simp only [arc, Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero, e]
      omega
    · exact arc_succ a (p a) c
  constructor
  · intro h a c hc
    exact fun he => h a.succ c.succ ((ins_cycle_succ 1 p a c).mpr hc) ((hh a c).mpr he)
  · intro h a c hc
    revert hc
    refine Fin.cases ?_ (fun i => ?_) a
    · intro _
      rw [decomposeFin_symm_apply_zero]
      simp only [arc, Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_one]
      omega
    · refine Fin.cases ?_ (fun j => ?_) c
      · intro hc
        have he : (ins (1 : Fin (n+2)) p).SameCycle i.succ (0 : Fin (n+1)).succ := by
          rw [Fin.succ_zero_eq_one]
          exact hc.trans (by simpa using (SameCycle.rfl.apply_right :
            (ins 1 p).SameCycle 0 (ins 1 p 0)))
        have hf := h i 0 ((ins_cycle_succ 1 p i 0).mp he)
        rw [ins_succ]
        split_ifs with e
        · simp [arc]
        · simp only [arc, Fin.succ_le_succ_iff, Fin.not_lt_zero, false_and, false_or]
          intro hle
          apply hf
          have hp : p i ≠ 0 := by
            intro hpi
            exact e (by simp [hpi])
          exact Or.inr ⟨hle.1, Or.inr (Fin.pos_iff_ne_zero.mpr hp)⟩
      · intro hc
        exact fun he => h i j ((ins_cycle_succ 1 p i j).mp hc) ((hh i j).mp he)

private theorem ins_nc_zero {n : ℕ} (p : Perm (Fin n)) :
    IsNoncrossing (SameCycle.setoid (ins 0 p)) ↔ IsNoncrossing (SameCycle.setoid p) := by
  constructor
  · intro h a b c d ha hb hc hac hbd
    exact (ins_cycle_succ 0 p a b).mp (h a.succ b.succ c.succ d.succ
      (Fin.succ_lt_succ_iff.mpr ha) (Fin.succ_lt_succ_iff.mpr hb) (Fin.succ_lt_succ_iff.mpr hc)
      ((ins_cycle_succ 0 p a c).mpr hac) ((ins_cycle_succ 0 p b d).mpr hbd))
  · intro h a b c d ha hb hc hac hbd
    change (ins 0 p).SameCycle a c at hac
    change (ins 0 p).SameCycle b d at hbd
    change (ins 0 p).SameCycle a b
    revert ha hb hc hac hbd
    refine Fin.cases ?_ (fun i => ?_) a
    · intro ha hb _ hac _
      have hf : ins (0 : Fin (n+1)) p 0 = 0 := by simp
      exact (ne_of_lt (ha.trans hb) (hac.eq_of_left hf)).elim
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp
      · refine Fin.cases ?_ (fun k => ?_) c
        · simp
        · refine Fin.cases ?_ (fun l => ?_) d
          · simp
          · intro ha hb hc hac hbd
            exact (ins_cycle_succ 0 p i j).mpr (h i j k l
              (Fin.succ_lt_succ_iff.mp ha) (Fin.succ_lt_succ_iff.mp hb) (Fin.succ_lt_succ_iff.mp hc)
              ((ins_cycle_succ 0 p i k).mp hac) ((ins_cycle_succ 0 p j l).mp hbd))

private theorem ins_nc_one {n : ℕ} (p : Perm (Fin (n+1))) :
    IsNoncrossing (SameCycle.setoid (ins 1 p)) ↔ IsNoncrossing (SameCycle.setoid p) := by
  constructor
  · intro h a b c d ha hb hc hac hbd
    exact (ins_cycle_succ 1 p a b).mp (h a.succ b.succ c.succ d.succ
      (Fin.succ_lt_succ_iff.mpr ha) (Fin.succ_lt_succ_iff.mpr hb) (Fin.succ_lt_succ_iff.mpr hc)
      ((ins_cycle_succ 1 p a c).mpr hac) ((ins_cycle_succ 1 p b d).mpr hbd))
  · intro h a b c d ha hb hc hac hbd
    change (ins 1 p).SameCycle a c at hac
    change (ins 1 p).SameCycle b d at hbd
    change (ins 1 p).SameCycle a b
    revert ha hb hc hac hbd
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp
      · refine Fin.cases ?_ (fun k => ?_) c
        · simp
        · refine Fin.cases ?_ (fun l => ?_) d
          · simp
          · intro _ hb hc hac hbd
            have H (x : Fin (n+1)) : (ins 1 p).SameCycle 0 x.succ ↔ p.SameCycle 0 x := by
              rw [← Fin.succ_zero_eq_one, ins_cycle_zero, ins_cycle_succ]
            rw [H] at hac ⊢
            by_cases e : j = 0
            · subst j; exact SameCycle.rfl
            · exact h 0 j k l (Fin.pos_iff_ne_zero.mpr e) (Fin.succ_lt_succ_iff.mp hb)
                (Fin.succ_lt_succ_iff.mp hc) hac ((ins_cycle_succ 1 p j l).mp hbd)
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp
      · refine Fin.cases ?_ (fun k => ?_) c
        · simp
        · refine Fin.cases ?_ (fun l => ?_) d
          · simp
          · intro ha hb hc hac hbd
            exact (ins_cycle_succ 1 p i j).mpr (h i j k l
              (Fin.succ_lt_succ_iff.mp ha) (Fin.succ_lt_succ_iff.mp hb) (Fin.succ_lt_succ_iff.mp hc)
              ((ins_cycle_succ 1 p i k).mp hac) ((ins_cycle_succ 1 p j l).mp hbd))


private theorem ins_geo_zero {n : ℕ} (p : Perm (Fin (n+1))) :
    IsGeodesic (ins 0 p) ↔ IsGeodesic p := by
  let q : Fin (n+2) := (p⁻¹ 0).succ
  let s := p⁻¹ * finRotate (n+1)
  have he : ins 0 p * ins q s = finRotate (n+2) := by
    rw [finRotate_succ_eq_decomposeFin]
    ext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [q]
    · simp only [mul_apply, ins_succ]
      have h : (s i).succ = q ↔ (finRotate (n+1)) i = 0 := by
        simp [s, q]
      by_cases e : finRotate (n+1) i = 0
      · simp [h.mpr e, e]
      · rw [if_neg (fun he => e (h.mp he)), if_neg (show (finRotate (n+1) i).succ ≠ 1 from by
          rw [← Fin.succ_zero_eq_one]; exact fun h => e (Fin.succ_inj.mp h))]
        simp [s]
  have H : (ins 0 p)⁻¹ * finRotate (n+2) = ins q s := by
    rw [← he]
    simp
  rw [geo_cyc, geo_cyc, H, cyc_ins, cyc_ins]
  simp [q, s]
  omega

private theorem ins_geo_one {n : ℕ} (p : Perm (Fin (n+1))) :
    IsGeodesic (ins 1 p) ↔ IsGeodesic p := by
  let s := p⁻¹ * finRotate (n+1)
  have he : ins 1 p * ins 0 s = finRotate (n+2) := by
    rw [finRotate_succ_eq_decomposeFin]
    ext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · simp [s, decomposeFin_symm_apply_succ]
  have H : (ins 1 p)⁻¹ * finRotate (n+2) = ins 0 s := by
    rw [← he]
    simp
  rw [geo_cyc, geo_cyc, H, cyc_ins, cyc_ins]
  simp [s]
  omega

private theorem rot_trans {n : ℕ} (a b : Fin (n+2)) :
    ∃ k : ℕ, (finRotate (n+2)^k) a = b := by
  have h : (finRotate (n+2)).SameCycle a b :=
    isCycle_finRotate.sameCycle (by simp) (by simp)
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  exact ⟨k, hk⟩

private theorem geo_ordered_nc {n : ℕ} (p : Perm (Fin n)) (h : IsGeodesic p) :
    ordered p ∧ IsNoncrossing (SameCycle.setoid p) := by
  induction n with
  | zero =>
    exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ n ih =>
    cases n with
    | zero =>
      constructor
      · intro a b _
        have e : a = b := Fin.ext (by omega)
        subst b
        simp [arc]
      · intro a b _ _ hab
        exact (ne_of_lt hab (Fin.ext (by omega))).elim
    | succ n =>
      have hsum := (geo_cyc p).mp h
      change cyc p + cyc (p⁻¹ * finRotate (n+2)) = n+3 at hsum
      have hex : ∃ a, p a = a ∨ (p⁻¹ * finRotate (n+2)) a = a := by
        by_contra hh
        push Not at hh
        have h₁ := cyc_noFixed p fun a => (hh a).1
        have h₂ := cyc_noFixed (p⁻¹ * finRotate (n+2)) fun a => (hh a).2
        omega
      obtain ⟨a, ha⟩ := hex
      obtain ⟨k, hk⟩ := rot_trans a 0
      let g := finRotate (n+2)^k
      let r := g*p*g⁻¹
      have hr : IsGeodesic r := (conj_geo p k).mpr h
      have hfix : r 0 = 0 ∨ r 0 = 1 := by
        have hka : g a = 0 := hk
        have hks : g⁻¹ 0 = a := by rw [← hka]; simp
        rcases ha with hp | hp
        · left
          simp only [r, mul_apply, hks, hp, hka]
        · right
          have he : p a = finRotate (n+2) a := by
            have H := congrArg p hp
            simpa using H.symm
          have hc : Commute g (finRotate (n+2)) := (Commute.refl _).pow_left _
          simp only [r, mul_apply, hks, he]
          rw [← mul_apply, hc.eq, mul_apply, hka, finRotate_apply_zero]
      generalize hh : decomposeFin r = qt
      obtain ⟨q,t⟩ := qt
      have he : r = ins q t := by
        exact (decomposeFin.symm_apply_apply r).symm.trans (congrArg decomposeFin.symm hh)
      rw [he, decomposeFin_symm_apply_zero] at hfix
      rw [he] at hr
      have hgoal : ordered (ins q t) ∧ IsNoncrossing (SameCycle.setoid (ins q t)) := by
        rcases hfix with rfl | rfl
        · obtain ⟨ho, hn⟩ := ih t ((ins_geo_zero t).mp hr)
          exact ⟨(ins_ord_zero t).mpr ho, (ins_nc_zero t).mpr hn⟩
        · obtain ⟨ho, hn⟩ := ih t ((ins_geo_one t).mp hr)
          exact ⟨(ins_ord_one t).mpr ho, (ins_nc_one t).mpr hn⟩
      rw [← he] at hgoal
      exact ⟨(conj_ord p k).mp hgoal.1, (conj_nc p k).mp hgoal.2⟩

private theorem nc_leaf {n : ℕ} (P : Setoid (Fin (n+2))) (h : IsNoncrossing P) :
    (∃ a, ∀ b, P.r a b → a = b) ∨ (∃ a, P.r a (finRotate (n+2) a)) := by
  classical
  by_contra hn
  push Not at hn
  have hne : ∀ a, ∃ b, P.r a b ∧ a ≠ b := hn.1
  have hp : ∃ k : ℕ, ∃ a b : Fin (n+2), a < b ∧ P.r a b ∧ b.val - a.val = k := by
    obtain ⟨b,hb,hne⟩ := hne 0
    exact ⟨b.val, 0, b, Fin.pos_iff_ne_zero.mpr hne.symm, hb, by simp⟩
  obtain ⟨a,c,hac,hr,hgap⟩ := Nat.find_spec hp
  have hmin (i j : Fin (n+2)) (hij : i < j) (hrij : P.r i j) :
      Nat.find hp ≤ j.val - i.val := Nat.find_min' hp ⟨i,j,hij,hrij,rfl⟩
  have hf : a ≠ Fin.last (n+1) := by
    intro e
    subst a
    simp only [Fin.lt_def, Fin.val_last] at hac
    omega
  let b := finRotate (n+2) a
  have hbval : b.val = a.val + 1 := coe_finRotate_of_ne_last hf
  have hab : a < b := by change a.val < b.val; omega
  have hbc : b < c := by
    have he : b ≠ c := fun e => hn.2 a (show P.r a b from by rw [e]; exact hr)
    simp only [Fin.lt_def] at hac ⊢
    have hne : b.val ≠ c.val := fun e => he (Fin.ext e)
    omega
  obtain ⟨d,hd,hbd⟩ := hne b
  rcases lt_or_gt_of_ne hbd with hbd | hdb
  · by_cases hdc : d ≤ c
    · have H := hmin b d hbd hd
      simp only [Fin.lt_def, Fin.le_iff_val_le_val] at hab hbd hdc
      omega
    · have H := h a b c d hab hbc (lt_of_not_ge hdc) hr hd
      exact hn.2 a H
  · by_cases had : a ≤ d
    · have H := hmin d b hdb (P.iseqv.symm hd)
      simp only [Fin.lt_def, Fin.le_iff_val_le_val] at had hdb hbc
      omega
    · have H := h d a b c (lt_of_not_ge had) hab hbc (P.iseqv.symm hd) hr
      exact hn.2 a (P.iseqv.trans (P.iseqv.symm H) (P.iseqv.symm hd))


private theorem nc_restrict {n : ℕ} {P : Setoid (Fin (n+1))} (h : IsNoncrossing P) :
    IsNoncrossing (Setoid.comap Fin.succ P) := by
  intro a b c d ha hb hc
  exact h a.succ b.succ c.succ d.succ
    (Fin.succ_lt_succ_iff.mpr ha) (Fin.succ_lt_succ_iff.mpr hb) (Fin.succ_lt_succ_iff.mpr hc)

private theorem ins_setoid_zero {n : ℕ} (P : Setoid (Fin (n+1))) (p : Perm (Fin n))
    (h : SameCycle.setoid p = Setoid.comap Fin.succ P)
    (hz : ∀ b, P.r 0 b → 0 = b) :
    SameCycle.setoid (ins 0 p) = P := by
  have he (a b : Fin n) : p.SameCycle a b ↔ P.r a.succ b.succ :=
    Iff.of_eq (congrArg (fun R : Setoid (Fin n) => R.r a b) h)
  have hf : ins (0 : Fin (n+1)) p 0 = 0 := by simp
  apply Setoid.ext
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · exact ⟨fun _ => P.iseqv.refl _, fun _ => SameCycle.rfl⟩
  · exact ⟨fun h => (Fin.succ_ne_zero j (h.eq_of_left hf).symm).elim,
      fun h => (Fin.succ_ne_zero j (hz _ h).symm).elim⟩
  · exact ⟨fun h => (Fin.succ_ne_zero i (h.eq_of_right hf)).elim,
      fun h => (Fin.succ_ne_zero i (hz _ (P.iseqv.symm h)).symm).elim⟩
  · exact (ins_cycle_succ 0 p i j).trans (he i j)

private theorem ins_setoid_one {n : ℕ} (P : Setoid (Fin (n+2))) (p : Perm (Fin (n+1)))
    (h : SameCycle.setoid p = Setoid.comap Fin.succ P)
    (hz : P.r 0 1) :
    SameCycle.setoid (ins 1 p) = P := by
  have he (a b : Fin (n+1)) : p.SameCycle a b ↔ P.r a.succ b.succ :=
    Iff.of_eq (congrArg (fun R : Setoid (Fin (n+1)) => R.r a b) h)
  have e (i : Fin (n+1)) : (ins 1 p).SameCycle 0 i.succ ↔ P.r 0 i.succ := by
    rw [← Fin.succ_zero_eq_one, ins_cycle_zero, ins_cycle_succ, he, Fin.succ_zero_eq_one]
    exact ⟨P.iseqv.trans hz, P.iseqv.trans (P.iseqv.symm hz)⟩
  apply Setoid.ext
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · exact ⟨fun _ => P.iseqv.refl _, fun _ => SameCycle.rfl⟩
  · exact e j
  · exact ⟨fun h => P.iseqv.symm ((e i).mp h.symm), fun h => ((e i).mpr (P.iseqv.symm h)).symm⟩
  · exact (ins_cycle_succ 1 p i j).trans (he i j)

private theorem unrotate_setoid {n : ℕ} (k : ℕ) (P : Setoid (Fin (n+1))) (p : Perm (Fin (n+1)))
    (h : SameCycle.setoid p = Setoid.comap (finRotate (n+1)^k) P) :
    SameCycle.setoid ((finRotate (n+1)^k)*p*(finRotate (n+1)^k)⁻¹) = P := by
  let g := finRotate (n+1)^k
  apply Setoid.ext
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  change (g*p*g⁻¹).SameCycle (g a) (g b) ↔ P.r (g a) (g b)
  rw [sameCycle_conj]
  simp only [Perm.inv_def, symm_apply_apply]
  exact Iff.of_eq (congrArg (fun R : Setoid (Fin (n+1)) => R.r a b) h)

private theorem geo_surj {n : ℕ} (P : Setoid (Fin n)) (h : IsNoncrossing P) :
    ∃ p : Perm (Fin n), IsGeodesic p ∧ SameCycle.setoid p = P := by
  induction n with
  | zero =>
    refine ⟨1, by simp [IsGeodesic, transpositionLength], Setoid.ext fun a => Fin.elim0 a⟩
  | succ n ih =>
    cases n with
    | zero =>
      have hc (p : Perm (Fin (0+1))) : cyc p = 1 := by
        have hle := cyc_le p
        have H : Nonempty (Quotient (SameCycle.setoid p)) := ⟨Quotient.mk _ 0⟩
        have hpos : 0 < cyc p := Nat.card_pos
        omega
      refine ⟨1, (geo_cyc _).mpr (by rw [hc, hc]), Setoid.ext fun a b => ?_⟩
      have he : a = b := Fin.ext (by omega)
      subst b
      exact ⟨fun _ => P.iseqv.refl _, fun _ => SameCycle.rfl⟩
    | succ n =>
      rcases nc_leaf P h with ⟨a,ha⟩ | ⟨a,ha⟩
      · obtain ⟨k,hk⟩ := rot_trans 0 a
        let g := finRotate (n+2)^k
        let Q := Setoid.comap g P
        have hQ : IsNoncrossing Q := (nc_comap_rot k P).mpr h
        obtain ⟨p,hp,he⟩ := ih (Setoid.comap Fin.succ Q) (nc_restrict hQ)
        have hz (b : Fin (n+2)) : Q.r 0 b → 0 = b := by
          intro hb
          apply g.injective
          change g 0 = g b
          rw [hk]
          change P.r (g 0) (g b) at hb
          rw [show g 0 = a from hk] at hb
          exact ha _ hb
        exact ⟨g*(ins 0 p)*g⁻¹, (conj_geo _ k).mpr ((ins_geo_zero p).mpr hp),
          unrotate_setoid k P _ (ins_setoid_zero Q p he hz)⟩
      · obtain ⟨k,hk⟩ := rot_trans 0 a
        let g := finRotate (n+2)^k
        let Q := Setoid.comap g P
        have hQ : IsNoncrossing Q := (nc_comap_rot k P).mpr h
        obtain ⟨p,hp,he⟩ := ih (Setoid.comap Fin.succ Q) (nc_restrict hQ)
        have hz : Q.r 0 1 := by
          change P.r (g 0) (g 1)
          have hg : g 0 = a := hk
          have hc : Commute g (finRotate (n+2)) := (Commute.refl _).pow_left _
          rw [hg, ← finRotate_apply_zero (n := n+1), ← mul_apply, hc.eq, mul_apply, hg]
          exact ha
        exact ⟨g*(ins 1 p)*g⁻¹, (conj_geo _ k).mpr ((ins_geo_one p).mpr hp),
          unrotate_setoid k P _ (ins_setoid_one Q p he hz)⟩

theorem geodesic_equiv (n : ℕ) : ∃ e : {σ : Perm (Fin n) // IsGeodesic σ} ≃
    {P : Setoid (Fin n) // IsNoncrossing P}, ∀ σ, (e σ).1 = SameCycle.setoid σ.1 := by
  classical
  let f (σ : {σ : Perm (Fin n) // IsGeodesic σ}) : {P : Setoid (Fin n) // IsNoncrossing P} :=
    ⟨SameCycle.setoid σ.1, (geo_ordered_nc σ.1 σ.2).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      exact ord_unique (geo_ordered_nc a.1 a.2).1 (geo_ordered_nc b.1 b.2).1 (congrArg Subtype.val h)
    · intro P
      obtain ⟨p,hp,he⟩ := geo_surj P.1 P.2
      exact ⟨⟨p,hp⟩, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩


section Words

open Finset

variable {α : Type*} [LinearOrder α]

private def WordOK (s : Finset α) (w : α → ℕ) : Prop :=
  (∑ i ∈ s, w i) = s.card ∧
  ∀ a : α, (s.filter (· < a)).card ≤ ∑ i ∈ s.filter (· < a), w i

private structure LabelsOK (s : Finset α) (w : α → ℕ) (f : α → α) : Prop where
  outside : ∀ x, x ∉ s → f x = x
  inside : ∀ x ∈ s, f x ∈ s
  below : ∀ x ∈ s, f x ≤ x
  idem : ∀ x ∈ s, f (f x) = f x
  nc : ∀ a b c d, a ∈ s → b ∈ s → c ∈ s → d ∈ s →
    a < b → b < c → c < d → f a = f c → f b = f d → f a = f b
  sizes : ∀ x ∈ s, (s.filter (fun y => f y = x)).card = w x

private theorem labels_word {s : Finset α} {w : α → ℕ} {f : α → α}
    (h : LabelsOK s w f) : WordOK s w := by
  constructor
  · rw [show (∑ i ∈ s, w i) = ∑ i ∈ s, (s.filter (fun j => f j = i)).card from
      sum_congr rfl (fun i hi => (h.sizes i hi).symm)]
    exact (card_eq_sum_card_fiberwise (fun x hx => h.inside x hx)).symm
  · intro a
    rw [show (∑ i ∈ s.filter (· < a), w i) = ∑ i ∈ s.filter (· < a),
      (s.filter (fun j => f j = i)).card from
      sum_congr rfl (fun i hi => (h.sizes i (mem_filter.mp hi).1).symm),
      sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro i hi
    obtain ⟨his, hil⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨his, mem_filter.mpr ⟨h.inside i his, (h.below i his).trans_lt hil⟩⟩

private theorem label_positive {s : Finset α} {w : α → ℕ} {f : α → α}
    (h : LabelsOK s w f) {x : α} (hx : x ∈ s) : 0 < w (f x) := by
  rw [← h.sizes _ (h.inside x hx), card_pos]
  exact ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩

private theorem label_fiber_interval {s : Finset α} {w : α → ℕ} {f : α → α}
    (h : LabelsOK s w f) {a : α} (ha : a ∈ s) (hw : 0 < w a)
    (hlast : ∀ x ∈ s, a < x → w x = 0) :
    ∃ b ∈ s, a ≤ b ∧ s.filter (fun x => f x = a) = s.filter (fun x => a ≤ x ∧ x ≤ b) := by
  let t := s.filter (fun x => f x = a)
  have ht : t.Nonempty := card_pos.mp (by simpa [t, h.sizes a ha] using hw)
  obtain ⟨x,hx⟩ := (show t.Nonempty from ht)
  have hxa := (mem_filter.mp hx).2
  have hfa : f a = a := by
    have := h.idem x (mem_filter.mp hx).1
    rwa [hxa] at this
  let b := t.max' ht
  have hb : b ∈ t := max'_mem _ _
  have hbs := (mem_filter.mp hb).1
  have hfb := (mem_filter.mp hb).2
  have hab : a ≤ b := by simpa only [hfb] using h.below b hbs
  refine ⟨b,hbs,hab,?_⟩
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy,hfy⟩
    exact ⟨hy, by simpa only [hfy] using h.below y hy, le_max' t y (mem_filter.mpr ⟨hy,hfy⟩)⟩
  · rintro ⟨hy,hay,hyb⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have hlt : f y < a := by
      have := label_positive h hy
      by_contra hle
      have : w (f y) = 0 := hlast _ (h.inside y hy) (lt_of_le_of_ne (le_of_not_gt hle) (Ne.symm hn))
      omega
    have hay' : a < y := lt_of_le_of_ne hay (fun e => hn (e ▸ hfa))
    have hyb' : y < b := lt_of_le_of_ne hyb (fun e => hn (e.symm ▸ hfb))
    have he := h.nc (f y) a y b (h.inside y hy) ha hy hbs hlt hay' hyb'
      (h.idem y hy) (hfa.trans hfb.symm)
    exact hn ((h.idem y hy).symm.trans (he.trans hfa))

private theorem initial_segment_card (s : Finset α) (k : ℕ) (hk : 0 < k) (hle : k ≤ s.card) :
    ∃ b ∈ s, (s.filter (· ≤ b)).card = k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := card_pos.mp (by omega)
    let a := s.max' hs
    have ha : a ∈ s := max'_mem _ _
    by_cases h : k = s.card
    · refine ⟨a,ha,?_⟩
      rw [filter_eq_self.mpr (fun x hx => le_max' s x hx), h]
    · have he : k ≤ (s.erase a).card := by rw [card_erase_of_mem ha]; omega
      obtain ⟨b,hb,hcard⟩ := ih (s.erase a) (erase_ssubset ha) he
      obtain ⟨hba,hbs⟩ := mem_erase.mp hb
      have hba' := lt_of_le_of_ne (le_max' s b hbs) hba
      refine ⟨b,hbs,?_⟩
      rw [← hcard]
      congr 1
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hx,hxb⟩ => ⟨⟨ne_of_lt (hxb.trans_lt hba'), hx⟩,hxb⟩,
        fun ⟨⟨_,hx⟩,hxb⟩ => ⟨hx,hxb⟩⟩

private theorem word_tail_block {s : Finset α} {w : α → ℕ} (h : WordOK s w)
    {a : α} (ha : a ∈ s) (hp : 0 < w a) (hlast : ∀ x ∈ s, a < x → w x = 0) :
    ∃ b ∈ s, a ≤ b ∧ (s.filter (fun x => a ≤ x ∧ x ≤ b)).card = w a := by
  let t := s.filter (a ≤ ·)
  have hsum : ∑ x ∈ t, w x = w a := by
    apply sum_eq_single a
    · intro x hx hxa
      exact hlast x (mem_filter.mp hx).1 (lt_of_le_of_ne (mem_filter.mp hx).2 hxa.symm)
    · intro hh; exact (hh (mem_filter.mpr ⟨ha,le_rfl⟩)).elim
  have hle : w a ≤ t.card := by
    have hs := sum_filter_add_sum_filter_not s (· < a) w
    have hc := card_filter_add_card_filter_not (s := s) (· < a)
    simp only [not_lt, ← show t = s.filter (a ≤ ·) from rfl] at hs hc
    have hh := h.2 a
    have htotal := h.1
    omega
  obtain ⟨b,hb,hcard⟩ := initial_segment_card t (w a) hp hle
  exact ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2,by simpa only [t, filter_filter] using hcard⟩

private theorem word_delete_block {s : Finset α} {w : α → ℕ} (h : WordOK s w)
    {a b : α} (ha : a ∈ s) (hab : a ≤ b) (hlast : ∀ x ∈ s, a < x → w x = 0)
    (hc : (s.filter (fun x => a ≤ x ∧ x ≤ b)).card = w a) :
    WordOK (s \ s.filter (fun x => a ≤ x ∧ x ≤ b)) w := by
  let B := s.filter (fun x => a ≤ x ∧ x ≤ b)
  let t := s \ B
  have hBa : a ∈ B := mem_filter.mpr ⟨ha,le_rfl,hab⟩
  have hsum : ∑ x ∈ B, w x = w a := by
    apply sum_eq_single a
    · intro x hx hxa
      exact hlast x (mem_filter.mp hx).1 (lt_of_le_of_ne (mem_filter.mp hx).2.1 hxa.symm)
    · exact fun h => (h hBa).elim
  change WordOK t w
  constructor
  · have H := sum_sdiff (f := w) (filter_subset (fun x => a ≤ x ∧ x ≤ b) s)
    have H' := card_sdiff_of_subset (filter_subset (fun x => a ≤ x ∧ x ≤ b) s)
    change (∑ x ∈ t, w x) + (∑ x ∈ B, w x) = _ at H
    change t.card = s.card - B.card at H'
    change B.card = w a at hc
    have hh := h.1
    omega
  · intro c
    by_cases hca : c ≤ b
    · have he : t.filter (· < c) = s.filter (· < min c a) := by
        ext x
        simp only [t, B, mem_filter, mem_sdiff, lt_min_iff]
        constructor
        · rintro ⟨⟨hs,hn⟩,hxc⟩
          refine ⟨hs,hxc,lt_of_not_ge fun hax => hn ⟨hs,hax,hxc.le.trans hca⟩⟩
        · rintro ⟨hs,hxc,hxa⟩
          exact ⟨⟨hs,fun hh => (not_le_of_gt hxa) hh.2.1⟩,hxc⟩
      rw [he]
      exact h.2 _
    · have hsub : B ⊆ s.filter (· < c) := fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2.trans_lt (lt_of_not_ge hca)⟩
      have he : t.filter (· < c) = s.filter (· < c) \ B := by
        ext x; simp only [t, mem_filter, mem_sdiff]; tauto
      rw [he]
      have H := sum_sdiff (f := w) hsub
      have H' := card_sdiff_of_subset hsub
      have H'' := h.2 c
      change B.card = w a at hc
      omega

private theorem label_del {s : Finset α} {w : α → ℕ} {f : α → α}
    (h : LabelsOK s w f) {a b : α} (hB : s.filter (fun x => f x = a) = s.filter (fun x => a ≤ x ∧ x ≤ b)) :
    LabelsOK (s \ s.filter (fun x => a ≤ x ∧ x ≤ b)) w
      (fun x => if x ∈ s \ s.filter (fun x => a ≤ x ∧ x ≤ b) then f x else x) := by
  let B := s.filter (fun x => a ≤ x ∧ x ≤ b)
  let t := s \ B
  let g := fun x => if x ∈ t then f x else x
  have he (x : α) (hx : x ∈ s) : x ∈ B ↔ f x = a := by
    change x ∈ s.filter (fun x => a ≤ x ∧ x ≤ b) ↔ _
    rw [← hB]
    simp [hx]
  have hmem (x : α) (hx : x ∈ t) : f x ∈ t := by
    obtain ⟨hs,hnot⟩ := mem_sdiff.mp hx
    have hf := h.inside x hs
    refine mem_sdiff.mpr ⟨hf,?_⟩
    intro hh
    apply hnot
    exact (he x hs).mpr ((h.idem x hs).symm.trans ((he _ hf).mp hh))
  change LabelsOK t w g
  refine ⟨fun x hx => if_neg hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [g, if_pos hx] using hmem x hx
  · intro x hx
    simpa only [g, if_pos hx] using h.below x (mem_sdiff.mp hx).1
  · intro x hx
    simpa only [g, if_pos hx, if_pos (hmem x hx)] using h.idem x (mem_sdiff.mp hx).1
  · intro i j k l hi hj hk hl hij hjk hkl hik hjl
    simp only [g, if_pos hi, if_pos hj, if_pos hk, if_pos hl] at *
    exact h.nc i j k l (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
      (mem_sdiff.mp hk).1 (mem_sdiff.mp hl).1 hij hjk hkl hik hjl
  · intro x hx
    rw [← h.sizes x (mem_sdiff.mp hx).1]
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy,hyx⟩
      exact ⟨(mem_sdiff.mp hy).1, by simpa only [g, if_pos hy] using hyx⟩
    · rintro ⟨hy,hyx⟩
      have hn : y ∉ B := by
        intro hh
        have hxa := ((he y hy).mp hh).symm.trans hyx
        have hf : f x = x := by simpa only [hyx] using h.idem y hy
        exact (mem_sdiff.mp hx).2 ((he x (mem_sdiff.mp hx).1).mpr (hf.trans hxa.symm))
      have ht : y ∈ t := mem_sdiff.mpr ⟨hy,hn⟩
      exact ⟨ht, by simpa only [g, if_pos ht] using hyx⟩

private theorem label_insert {s : Finset α} {w : α → ℕ} {a b : α} (ha : a ∈ s) (hab : a ≤ b)
    (hcard : (s.filter (fun x => a ≤ x ∧ x ≤ b)).card = w a)
    (hlast : ∀ x ∈ s, a < x → w x = 0) {g : α → α}
    (hg : LabelsOK (s \ s.filter (fun x => a ≤ x ∧ x ≤ b)) w g) :
    LabelsOK s w (fun x => if x ∈ s.filter (fun x => a ≤ x ∧ x ≤ b) then a else g x) := by
  let B := s.filter (fun x => a ≤ x ∧ x ≤ b)
  let t := s \ B
  let f := fun x => if x ∈ B then a else g x
  have hBa : a ∈ B := mem_filter.mpr ⟨ha,le_rfl,hab⟩
  have hgt (x : α) (hx : x ∈ t) : g x ∈ t := hg.inside x hx
  have hfg (x : α) (hx : x ∈ t) : f x = g x := if_neg (mem_sdiff.mp hx).2
  have hft (x : α) (hx : x ∈ t) : f x ∈ t := by rw [hfg x hx]; exact hgt x hx
  have hfB (x : α) (hx : x ∈ B) : f x = a := if_pos hx
  have hBt (x : α) (hx : x ∈ s) (hn : x ∉ B) : x ∈ t := mem_sdiff.mpr ⟨hx,hn⟩
  have hsep (x y : α) (hx : x ∈ B) (hy : y ∈ t) : f x ≠ f y :=
    fun e => (mem_sdiff.mp (hft y hy)).2 (e ▸ (by rw [hfB x hx]; exact hBa))
  have hconv (x y z : α) (hx : x ∈ B) (hz : z ∈ B) (hy : y ∈ s)
      (hxy : x < y) (hyz : y < z) : y ∈ B :=
    mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.1.trans hxy.le, hyz.le.trans (mem_filter.mp hz).2.2⟩
  change LabelsOK s w f
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hn : x ∉ B := fun h => hx (mem_filter.mp h).1
    exact (if_neg hn).trans (hg.outside x fun h => hx (mem_sdiff.mp h).1)
  · intro x hx
    by_cases hn : x ∈ B
    · rw [hfB x hn]; exact ha
    · exact (mem_sdiff.mp (hft x (hBt x hx hn))).1
  · intro x hx
    by_cases hn : x ∈ B
    · rw [hfB x hn]; exact (mem_filter.mp hn).2.1
    · rw [hfg x (hBt x hx hn)]; exact hg.below x (hBt x hx hn)
  · intro x hx
    by_cases hn : x ∈ B
    · rw [hfB x hn, hfB a hBa]
    · have ht := hBt x hx hn
      rw [hfg x ht, hfg _ (hgt x ht), hg.idem x ht]
  · intro i j k l hi hj hk hl hij hjk hkl hik hjl
    by_cases hBi : i ∈ B
    · have hkB : k ∈ B := by
        by_contra hkn
        exact hsep i k hBi (hBt k hk hkn) hik
      have hjB := hconv i j k hBi hkB hj hij hjk
      rw [hfB i hBi, hfB j hjB]
    · by_cases hBj : j ∈ B
      · have hlB : l ∈ B := by
          by_contra hln
          exact hsep j l hBj (hBt l hl hln) hjl
        have hkB := hconv j k l hBj hlB hk hjk hkl
        exact (hsep k i hkB (hBt i hi hBi) hik.symm).elim
      · have hkB : k ∉ B := fun hkB => hsep k i hkB (hBt i hi hBi) hik.symm
        have hlB : l ∉ B := fun hlB => hsep l j hlB (hBt j hj hBj) hjl.symm
        have hit := hBt i hi hBi
        have hjt := hBt j hj hBj
        have hkt := hBt k hk hkB
        have hlt := hBt l hl hlB
        simp only [hfg i hit, hfg j hjt, hfg k hkt, hfg l hlt] at hik hjl ⊢
        exact hg.nc i j k l hit hjt hkt hlt hij hjk hkl hik hjl
  · intro x hx
    by_cases hBx : x ∈ B
    · by_cases he : x = a
      · subst x
        rw [← hcard]
        congr 1
        ext y
        constructor
        · intro hy
          obtain ⟨hys,hyf⟩ := mem_filter.mp hy
          by_contra hyn
          exact hsep a y hBa (hBt y hys hyn) ((hfB a hBa).trans hyf.symm)
        · intro hy
          exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hfB y hy⟩
      · have hw : w x = 0 := hlast x hx (lt_of_le_of_ne (mem_filter.mp hBx).2.1 (Ne.symm he))
        rw [hw, card_eq_zero, filter_eq_empty_iff]
        intro y hy hyf
        by_cases hyB : y ∈ B
        · exact he (hyf.symm.trans (hfB y hyB))
        · exact (mem_sdiff.mp (hft y (hBt y hy hyB))).2 (hyf.symm ▸ hBx)
    · have ht := hBt x hx hBx
      rw [← hg.sizes x ht]
      congr 1
      ext y
      constructor
      · intro hy
        obtain ⟨hys,hyf⟩ := mem_filter.mp hy
        have hn : y ∉ B := fun hh => hBx (hyf ▸ (hfB y hh).symm ▸ hBa)
        exact mem_filter.mpr ⟨hBt y hys hn,(hfg _ (hBt y hys hn)).symm.trans hyf⟩
      · intro hy
        obtain ⟨hyt,hyf⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(mem_sdiff.mp hyt).1,(hfg y hyt).trans hyf⟩

private theorem word_label_unique (s : Finset α) (w : α → ℕ) (h : WordOK s w) :
    ∃! f : α → α, LabelsOK s w f := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s
      refine ⟨id, ⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> try simp
      intro f hf
      funext x
      exact hf.outside x (by simp)
    · have hpos : 0 < ∑ x ∈ s, w x := by rw [h.1]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
      obtain ⟨a,ha,hmax⟩ := exists_max_image (s.filter (fun x => 0 < w x)) id
        (by obtain ⟨x,hx,hpx⟩ := (sum_pos_iff_of_nonneg (fun x _ => Nat.zero_le (w x))).mp hpos
            exact ⟨x,mem_filter.mpr ⟨hx,hpx⟩⟩)
      obtain ⟨ha,hwa⟩ := mem_filter.mp ha
      have hlast (x : α) (hx : x ∈ s) (hax : a < x) : w x = 0 := by
        by_contra hn
        exact (not_le_of_gt hax) (hmax x (mem_filter.mpr ⟨hx,Nat.pos_of_ne_zero hn⟩))
      obtain ⟨b,hbs,hab,hcard⟩ := word_tail_block h ha hwa hlast
      let B := s.filter (fun x => a ≤ x ∧ x ≤ b)
      let t := s \ B
      have hBa : a ∈ B := mem_filter.mpr ⟨ha,le_rfl,hab⟩
      have ht : t ⊂ s := by
        apply ssubset_iff_subset_ne.mpr
        exact ⟨sdiff_subset, fun e => (mem_sdiff.mp (e.symm ▸ ha)).2 hBa⟩
      obtain ⟨g,hg,hgu⟩ := ih t ht (word_delete_block h ha hab hlast hcard)
      let f := fun x => if x ∈ B then a else g x
      refine ⟨f,label_insert ha hab hcard hlast hg,?_⟩
      intro f' hf'
      obtain ⟨c,hcs,hac,hfiber⟩ := label_fiber_interval hf' ha hwa hlast
      have hB : s.filter (fun x => f' x = a) = B := by
        rw [hfiber]
        have hc : (s.filter (fun x => a ≤ x ∧ x ≤ c)).card = w a := hfiber ▸ hf'.sizes a ha
        rcases le_total b c with hbc | hcb
        · symm
          apply eq_of_subset_of_card_le
          · intro x hx
            obtain ⟨hx,hl,hu⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨hx,hl,hu.trans hbc⟩
          · rw [hc, hcard]
        · apply eq_of_subset_of_card_le
          · intro x hx
            obtain ⟨hx,hl,hu⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨hx,hl,hu.trans hcb⟩
          · rw [hcard, hc]
      have he : (fun x => if x ∈ t then f' x else x) = g := hgu _ (label_del hf' hB)
      funext x
      by_cases hx : x ∈ B
      · have H : x ∈ s.filter (fun x => f' x = a) := hB.symm ▸ hx
        exact (mem_filter.mp H).2.trans (if_pos hx).symm
      · have he' := congrFun he x
        by_cases hxs : x ∈ s
        · have hxt : x ∈ t := mem_sdiff.mpr ⟨hxs,hx⟩
          simpa only [f, if_neg hx, if_pos hxt] using he'
        · rw [hf'.outside x hxs, show f x = g x from if_neg hx, hg.outside x (fun hh => hxs (mem_sdiff.mp hh).1)]

end Words


section Encoding

open Finset

private noncomputable def minLabel {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Fin n := by
  classical
  exact (univ.filter (P.r x)).min' ⟨x,mem_filter.mpr ⟨mem_univ x,P.iseqv.refl x⟩⟩

private theorem minLabel_rel {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    P.r x (minLabel P x) := by
  classical
  exact (mem_filter.mp (min'_mem _ _)).2

private theorem minLabel_le {n : ℕ} (P : Setoid (Fin n)) {x y : Fin n} (h : P.r x y) :
    minLabel P x ≤ y := by
  classical
  exact min'_le _ _ (mem_filter.mpr ⟨mem_univ y,h⟩)

private theorem minLabel_eq {n : ℕ} (P : Setoid (Fin n)) (x y : Fin n) :
    minLabel P x = minLabel P y ↔ P.r x y := by
  constructor
  · intro h
    exact P.iseqv.trans (minLabel_rel P x) (P.iseqv.symm (h.symm ▸ minLabel_rel P y))
  · intro h
    exact le_antisymm
      (minLabel_le P (P.iseqv.trans h (minLabel_rel P y)))
      (minLabel_le P (P.iseqv.trans (P.iseqv.symm h) (minLabel_rel P x)))

private noncomputable def partitionWord {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : ℕ :=
  (univ.filter (fun y => minLabel P y = x)).card

private theorem partitionLabels {n : ℕ} (P : Setoid (Fin n)) (h : IsNoncrossing P) :
    LabelsOK univ (partitionWord P) (minLabel P) := by
  refine ⟨by simp,by simp,?_,?_,?_,fun _ _ => rfl⟩
  · intro x _
    exact minLabel_le P (P.iseqv.refl x)
  · intro x _
    exact (minLabel_eq P _ _).mpr (P.iseqv.symm (minLabel_rel P x))
  · intro a b c d _ _ _ _ ha hb hc hac hbd
    exact (minLabel_eq P _ _).mpr (h a b c d ha hb hc
      ((minLabel_eq P _ _).mp hac) ((minLabel_eq P _ _).mp hbd))

private theorem minLabel_ker {n : ℕ} (f : Fin n → Fin n) (w : Fin n → ℕ)
    (h : LabelsOK univ w f) : minLabel (Setoid.ker f) = f := by
  funext x
  apply le_antisymm
  · exact minLabel_le _ (show f x = f (f x) from (h.idem x (mem_univ x)).symm)
  · have he : f x = f (minLabel (Setoid.ker f) x) := minLabel_rel (Setoid.ker f) x
    rw [he]
    exact h.below _ (mem_univ _)

private theorem partitionWord_inj {n : ℕ} {P Q : Setoid (Fin n)}
    (hp : IsNoncrossing P) (hq : IsNoncrossing Q)
    (h : partitionWord P = partitionWord Q) : P = Q := by
  have H := partitionLabels P hp
  have H' := partitionLabels Q hq
  rw [← h] at H'
  obtain ⟨f,hf,hu⟩ := word_label_unique univ (partitionWord P) (labels_word H)
  have e := (hu _ H).trans (hu _ H').symm
  apply Setoid.ext
  intro a b
  rw [← minLabel_eq P a b, ← minLabel_eq Q a b, e]

private theorem partitionWord_surj {n : ℕ} (w : Fin n → ℕ) (h : WordOK univ w) :
    ∃ P : Setoid (Fin n), IsNoncrossing P ∧ partitionWord P = w := by
  obtain ⟨f,hf,-⟩ := word_label_unique univ w h
  refine ⟨Setoid.ker f, ?_, ?_⟩
  · intro a b c d ha hb hc
    exact hf.nc a b c d (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) ha hb hc
  · funext x
    unfold partitionWord
    rw [minLabel_ker f w hf]
    exact hf.sizes x (mem_univ _)

private theorem card_label_fiber {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    Nat.card {x : Fin n // f x = j} = (univ.filter (fun x => f x = j)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem block_word {n : ℕ} (P : Setoid (Fin n)) (j : ℕ) (hj : 0 < j) :
    blocksOfSize P j = Nat.card {x : Fin n // partitionWord P x = j} := by
  classical
  let f := minLabel P
  have hid (x : Fin n) : f (f x) = f x := (minLabel_eq P _ _).mpr (P.iseqv.symm (minLabel_rel P x))
  let g (B : Quotient P) : Fin n := Quotient.lift f (fun _ _ h => (minLabel_eq P _ _).mpr h) B
  have hg (x : Fin n) : g (Quotient.mk P x) = f x := rfl
  have hi : Function.Injective g := by
    intro B C
    refine Quotient.inductionOn₂ B C ?_
    intro a b h
    exact Quotient.sound ((minLabel_eq P a b).mp h)
  have hf (B : Quotient P) :
      Nat.card {i : Fin n // Quotient.mk P i = B} = partitionWord P (g B) := by
    refine Quotient.inductionOn B ?_
    intro x
    change Nat.card {i : Fin n // Quotient.mk P i = Quotient.mk P x} = (univ.filter (fun y => f y = f x)).card
    trans Nat.card {i : Fin n // f i = f x}
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
        ⟨fun h => (minLabel_eq P _ _).mpr (Quotient.exact h),
         fun h => Quotient.sound ((minLabel_eq P _ _).mp h)⟩)
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let h (B : {B : Quotient P // Nat.card {i : Fin n // Quotient.mk P i = B} = j}) :
      {x : Fin n // partitionWord P x = j} := ⟨g B.1, (hf B.1).symm.trans B.2⟩
  apply Nat.card_congr (Equiv.ofBijective h ⟨?_,?_⟩)
  · intro a b hab
    exact Subtype.ext (hi (congrArg Subtype.val hab))
  · intro x
    have hpos : 0 < (univ.filter (fun y => f y = x.1)).card := by
      change 0 < partitionWord P x.1
      rw [x.2]
      exact hj
    obtain ⟨y,hy⟩ := card_pos.mp hpos
    have hy' : f y = x.1 := (mem_filter.mp hy).2
    have he : g (Quotient.mk P y) = x.1 := hy'
    have hc : Nat.card {i : Fin n // Quotient.mk P i = Quotient.mk P y} = j := by
      rw [hf, he, x.2]
    exact ⟨⟨Quotient.mk P y,hc⟩,Subtype.ext he⟩

private def WordSet (n : ℕ) (m : Fin n → ℕ) :=
  {w : Fin n → ℕ // WordOK univ w ∧ ∀ i : Fin n, Nat.card {x : Fin n // w x = i.val+1} = m i}

private theorem partitionWord_equiv (n : ℕ) (m : Fin n → ℕ) :
    Nat.card {P : Setoid (Fin n) // IsNoncrossing P ∧
      ∀ i : Fin n, blocksOfSize P (i.val+1) = m i} = Nat.card (WordSet n m) := by
  classical
  let f (P : {P : Setoid (Fin n) // IsNoncrossing P ∧
      ∀ i : Fin n, blocksOfSize P (i.val+1) = m i}) : WordSet n m :=
    ⟨partitionWord P.1, labels_word (partitionLabels P.1 P.2.1), fun i =>
      (block_word P.1 (i.val+1) (by omega)).symm.trans (P.2.2 i)⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b h
    exact Subtype.ext (partitionWord_inj a.2.1 b.2.1 (congrArg Subtype.val h))
  · intro w
    obtain ⟨P,hP,hPw⟩ := partitionWord_surj w.1 w.2.1
    refine ⟨⟨P,hP,?_⟩,Subtype.ext hPw⟩
    intro i
    rw [block_word P _ (by omega), hPw]
    exact w.2.2 i

end Encoding


section CycleLemma

open Finset
open scoped Fin.NatCast Fin

private def freq {n : ℕ} (m : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cases (n+1 - ∑ i, m i) m

private def RawWord (n : ℕ) (m : Fin n → ℕ) :=
  {w : Fin (n+1) → Fin (n+1) // ∀ i, Nat.card {x : Fin (n+1) // w x = i} = freq m i}

private def pref {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, (((w (i : Fin (n+1))).val : ℤ) - 1)

private def shift {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (k : Fin (n+1)) :
    Fin (n+1) → Fin (n+1) := fun i => w (k + i)

private theorem shift_shift {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (a b : Fin (n+1)) :
    shift (shift w a) b = shift w (a+b) := by
  funext i
  simp [shift, add_assoc]

private theorem shift_zero {n : ℕ} (w : Fin (n+1) → Fin (n+1)) : shift w 0 = w := by
  funext i
  simp [shift]

private theorem pref_add {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (k l : ℕ) :
    pref w (k+l) = pref w k + pref (shift w (k : Fin (n+1))) l := by
  unfold pref
  rw [sum_range_add]
  simp [shift, Nat.cast_add]

private theorem pref_total {n : ℕ} (w : Fin (n+1) → Fin (n+1))
    (h : ∑ i, (w i).val = n) :
    pref w (n+1) = -1 := by
  unfold pref
  have he : (∑ i ∈ range (n+1), (((w (i : Fin (n+1))).val : ℤ) - 1)) =
      ∑ i : Fin (n+1), (((w i).val : ℤ) - 1) := by
    simpa only [Fin.cast_val_eq_self] using (Fin.sum_univ_eq_sum_range (fun i : ℕ => ((w (i : Fin (n+1))).val : ℤ) - 1) (n+1)).symm
  rw [he, sum_sub_distrib]
  simp [← Nat.cast_sum, h]

private theorem pref_period {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (h : pref w (n+1) = -1) (l : ℕ) :
    pref w (n+1+l) = pref w l - 1 := by
  rw [pref_add, h]
  have he : ((n+1 : ℕ) : Fin (n+1)) = 0 := by apply Fin.ext; simp
  rw [he, shift_zero]
  omega

private def good {n : ℕ} (w : Fin (n+1) → Fin (n+1)) : Prop :=
  ∀ i : Fin (n+1), 0 ≤ pref w i.val

private theorem good_shift_iff {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (h : pref w (n+1) = -1)
    (k : Fin (n+1)) :
    good (shift w k) ↔ ∀ j : Fin (n+1),
      pref w k.val ≤ pref w j.val ∧ (j < k → pref w k.val < pref w j.val) := by
  have hp (l : ℕ) : pref w (k.val+l) = pref w k.val + pref (shift w k) l := by
    rw [pref_add]
    rw [Fin.cast_val_eq_self]
  constructor
  · intro hh j
    by_cases hj : j < k
    · have hlt : n+1+j.val-k.val < n+1 := by
        change j.val < k.val at hj; omega
      let l : Fin (n+1) := ⟨n+1+j.val-k.val,hlt⟩
      have hll : k.val + l.val = n+1+j.val := by dsimp [l]; omega
      have H := hp l.val
      rw [hll, pref_period w h] at H
      have hg := hh l
      exact ⟨by omega,fun _ => by omega⟩
    · have hj' : k.val ≤ j.val := le_of_not_gt hj
      let l : Fin (n+1) := ⟨j.val-k.val,by omega⟩
      have hl : k.val+l.val = j.val := by dsimp [l]; omega
      have H := hp l.val
      rw [hl] at H
      have hg := hh l
      exact ⟨by omega,fun he => (hj he).elim⟩
  · intro hh l
    have H := hp l.val
    by_cases hl : k.val+l.val < n+1
    · let j : Fin (n+1) := ⟨k.val+l.val,hl⟩
      have hj := (hh j).1
      change pref w k.val ≤ pref w (k.val+l.val) at hj
      omega
    · let j : Fin (n+1) := ⟨k.val+l.val-(n+1),by omega⟩
      have hj : j < k := by change j.val < k.val; dsimp [j]; omega
      have he : k.val+l.val = n+1+j.val := by dsimp [j]; omega
      rw [he, pref_period w h] at H
      have H' := (hh j).2 hj
      omega

private theorem cycle_lemma {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (h : pref w (n+1) = -1) :
    ∃! k : Fin (n+1), good (shift w k) := by
  classical
  obtain ⟨a,ha,hmin⟩ := exists_min_image (univ : Finset (Fin (n+1))) (fun j => pref w j.val)
    (⟨0,mem_univ _⟩)
  let s := univ.filter (fun j : Fin (n+1) => pref w j.val = pref w a.val)
  have hs : s.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let k := s.min' hs
  have hk := (mem_filter.mp (min'_mem s hs)).2
  have hmin' (j : Fin (n+1)) : pref w k.val ≤ pref w j.val := hk ▸ hmin j (mem_univ j)
  have hgood : good (shift w k) := (good_shift_iff w h k).mpr (fun j =>
    ⟨hmin' j,fun hj => by
      by_contra hn
      have he := le_antisymm (hmin' j) (le_of_not_gt hn)
      have hjs : j ∈ s := mem_filter.mpr ⟨mem_univ _,he.symm.trans hk⟩
      exact (not_le_of_gt hj) (min'_le s j hjs)⟩)
  refine ⟨k,hgood,?_⟩
  intro j hj
  have h := (good_shift_iff w h j).mp hj k
  have hh := (good_shift_iff w ‹pref w (n+1) = -1› k).mp hgood j
  apply le_antisymm
  · by_contra hn
    exact (not_lt_of_ge hh.1) (h.2 (lt_of_not_ge hn))
  · by_contra hn
    exact (not_lt_of_ge h.1) (hh.2 (lt_of_not_ge hn))

private theorem freq_sum {n : ℕ} (m : Fin n → ℕ)
    (hm : ∑ i : Fin n, (i.val+1)*m i = n) :
    ∑ i : Fin (n+1), freq m i = n+1 := by
  have hle : ∑ i : Fin n, m i ≤ n := by
    exact (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left (m i) (by omega : 0 < i.val+1))).trans_eq hm
  rw [Fin.sum_univ_succ]
  change n+1 - (∑ i, m i) + (∑ i, m i) = n+1
  omega

private theorem raw_total {n : ℕ} {m : Fin n → ℕ}
    (hm : ∑ i : Fin n, (i.val+1)*m i = n) (w : RawWord n m) :
    ∑ i : Fin (n+1), (w.1 i).val = n := by
  classical
  calc
    _ = ∑ j : Fin (n+1), ∑ i ∈ univ.filter (fun i => w.1 i = j), (w.1 i).val :=
      (sum_fiberwise univ w.1 (fun i => (w.1 i).val)).symm
    _ = ∑ j : Fin (n+1), j.val * freq m j := by
      apply sum_congr rfl
      intro j _
      rw [sum_eq_card_nsmul (fun i hi => congrArg Fin.val (mem_filter.mp hi).2), nsmul_eq_mul]
      rw [← Fintype.card_subtype (fun i => w.1 i = j), ← Nat.card_eq_fintype_card, w.2 j, mul_comm, Nat.cast_id]
    _ = n := by
      rw [Fin.sum_univ_succ]
      simpa [freq] using hm

private def shiftRaw {n : ℕ} {m : Fin n → ℕ} (w : RawWord n m) (k : Fin (n+1)) :
    RawWord n m :=
  ⟨shift w.1 k, fun j =>
    (Nat.card_congr (Equiv.subtypeEquiv (Equiv.addLeft k) (fun _ => Iff.rfl))).trans (w.2 j)⟩

private theorem shiftRaw_shift {n : ℕ} {m : Fin n → ℕ} (w : RawWord n m) (a b : Fin (n+1)) :
    shiftRaw (shiftRaw w a) b = shiftRaw w (a+b) := Subtype.ext (shift_shift w.1 a b)

private theorem shiftRaw_zero {n : ℕ} {m : Fin n → ℕ} (w : RawWord n m) :
    shiftRaw w 0 = w := Subtype.ext (shift_zero w.1)

private def GoodRaw (n : ℕ) (m : Fin n → ℕ) := {w : RawWord n m // good w.1}

private theorem goodRaw_card {n : ℕ} {m : Fin n → ℕ}
    (hm : ∑ i : Fin n, (i.val+1)*m i = n) :
    Nat.card (RawWord n m) = (n+1) * Nat.card (GoodRaw n m) := by
  let f (x : Fin (n+1) × GoodRaw n m) : RawWord n m := shiftRaw x.2.1 (-x.1)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      have ha : shiftRaw (f (a,x)) a = x.1 := by
        change shiftRaw (shiftRaw x.1 (-a)) a = _
        rw [shiftRaw_shift, neg_add_cancel, shiftRaw_zero]
      have hb : shiftRaw (f (a,x)) b = y.1 := by
        rw [h]
        change shiftRaw (shiftRaw y.1 (-b)) b = _
        rw [shiftRaw_shift, neg_add_cancel, shiftRaw_zero]
      obtain ⟨k,hk,hu⟩ := cycle_lemma (f (a,x)).1 (pref_total _ (raw_total hm (f (a,x))))
      have hga : good (shift (f (a,x)).1 a) := by
        change good (shiftRaw (f (a,x)) a).1; rw [ha]; exact x.2
      have hgb : good (shift (f (a,x)).1 b) := by
        change good (shiftRaw (f (a,x)) b).1; rw [hb]; exact y.2
      have he : a = b := (hu a hga).trans (hu b hgb).symm
      subst b
      exact Prod.ext rfl (Subtype.ext (ha.symm.trans hb))
    · intro w
      obtain ⟨k,hk,hu⟩ := cycle_lemma w.1 (pref_total _ (raw_total hm w))
      refine ⟨(k,⟨shiftRaw w k,hk⟩),?_⟩
      change shiftRaw (shiftRaw w k) (-k) = w
      rw [shiftRaw_shift, add_neg_cancel, shiftRaw_zero]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]
  simp

end CycleLemma


section Reconcile

open Finset
open scoped Fin.NatCast Fin

private theorem pref_small {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (k : ℕ) (hk : k ≤ n) :
    pref w k = ((∑ i : Fin n with i.val < k, (w i.castSucc).val : ℕ) : ℤ) - k := by
  unfold pref
  rw [sum_sub_distrib]
  have hs : (∑ i ∈ range k, ((w (i : Fin (n+1))).val : ℤ)) =
      ∑ i : Fin n with i.val < k, ((w i.castSucc).val : ℤ) := by
    apply sum_bij (fun i hi => (⟨i, (mem_range.mp hi).trans_le hk⟩ : Fin n))
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩
    · intro i hi j hj hij
      exact congrArg Fin.val hij
    · intro i hi
      exact ⟨i.val,mem_range.mpr (mem_filter.mp hi).2,Fin.ext rfl⟩
    · intro i hi
      have he : (i : Fin (n+1)) = (⟨i,(mem_range.mp hi).trans_le hk⟩ : Fin n).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega))
      rw [he]
  rw [hs, sum_const, card_range]
  simp

private theorem pref_last {n : ℕ} (w : Fin (n+1) → Fin (n+1)) :
    pref w n = ((∑ i : Fin n, (w i.castSucc).val : ℕ) : ℤ) - n := by
  rw [pref_small w n le_rfl, filter_eq_self.mpr (fun i _ => i.isLt)]

private theorem pref_at {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (k : Fin n) :
    pref w k.val = ((∑ i : Fin n with i < k, (w i.castSucc).val : ℕ) : ℤ) -
      (univ.filter (· < k)).card := by
  have he : (univ.filter (· < k)).card = k.val := by
    rw [show univ.filter (· < k) = Iio k from by ext x; simp, Fin.card_Iio]
  rw [pref_small w k.val k.isLt.le, he]
  rfl

private theorem last_zero {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (ht : ∑ i, (w i).val = n)
    (hg : good w) : w (Fin.last n) = 0 := by
  have h := hg (Fin.last n)
  change 0 ≤ pref w n at h
  rw [pref_last] at h
  rw [Fin.sum_univ_castSucc] at ht
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

private theorem full_fiber_count {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (h : w (Fin.last n) = 0)
    (j : Fin n) :
    Nat.card {x : Fin n // (w x.castSucc).val = j.val+1} =
      Nat.card {x : Fin (n+1) // w x = j.succ} := by
  let f (x : {x : Fin n // (w x.castSucc).val = j.val+1}) :
      {x : Fin (n+1) // w x = j.succ} :=
    ⟨x.1.castSucc, Fin.ext x.2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b hab
    exact Subtype.ext (Fin.castSucc_inj.mp (congrArg Subtype.val hab))
  · rintro ⟨x,hx⟩
    revert hx
    refine Fin.lastCases ?_ (fun x => ?_) x
    · intro hx
      exact (Fin.succ_ne_zero j (hx.symm.trans h)).elim
    · intro hx
      exact ⟨⟨x,congrArg Fin.val hx⟩,rfl⟩

private theorem all_fibers_count {n : ℕ} (w : Fin (n+1) → Fin (n+1)) :
    ∑ j : Fin (n+1), Nat.card {x : Fin (n+1) // w x = j} = n+1 := by
  classical
  rw [← Nat.card_sigma]
  simpa using Nat.card_congr (Equiv.sigmaFiberEquiv w)

private theorem positive_fibers_zero {n : ℕ} (w : Fin (n+1) → Fin (n+1)) (m : Fin n → ℕ)
    (h : ∀ j : Fin n, Nat.card {x : Fin (n+1) // w x = j.succ} = m j) :
    Nat.card {x : Fin (n+1) // w x = 0} = freq m 0 := by
  have hs := all_fibers_count w
  rw [Fin.sum_univ_succ] at hs
  simp only [h] at hs
  change _ = n+1 - ∑ j, m j
  omega

private theorem goodRaw_wordSet_card {n : ℕ} {m : Fin n → ℕ}
    (hm : ∑ i : Fin n, (i.val+1)*m i = n) :
    Nat.card (GoodRaw n m) = Nat.card (WordSet n m) := by
  classical
  have hzero (w : GoodRaw n m) : w.1.1 (Fin.last n) = 0 :=
    last_zero w.1.1 (raw_total hm w.1) w.2
  let f (w : GoodRaw n m) : WordSet n m :=
    ⟨fun i => (w.1.1 i.castSucc).val, ⟨⟨by
      have ht := raw_total hm w.1
      rw [Fin.sum_univ_castSucc, hzero] at ht
      simpa using ht,
      fun a => by
        have ha := w.2 a.castSucc
        change 0 ≤ pref w.1.1 a.val at ha
        rw [pref_at] at ha
        exact_mod_cast (sub_nonneg.mp ha)⟩,
      fun j => (full_fiber_count w.1.1 (hzero w) j).trans (w.1.2 j.succ)⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hzero, hzero]
    · apply Fin.ext
      exact congrFun (congrArg Subtype.val hxy) j
  · intro w
    have hsum : ∑ i : Fin n, w.1 i = n := by simpa using w.2.1.1
    have hw (i : Fin n) : w.1 i < n+1 :=
      Nat.lt_succ_of_le ((single_le_sum (fun j _ => Nat.zero_le (w.1 j)) (mem_univ i)).trans_eq hsum)
    let v : Fin (n+1) → Fin (n+1) := Fin.lastCases 0 (fun i => ⟨w.1 i,hw i⟩)
    have hvz : v (Fin.last n) = 0 := by simp [v]
    have hvc (i : Fin n) : (v i.castSucc).val = w.1 i := by simp [v]
    have hfreq (j : Fin n) : Nat.card {x : Fin (n+1) // v x = j.succ} = m j := by
      rw [← full_fiber_count v hvz j]
      simpa only [hvc] using w.2.2 j
    let r : RawWord n m := ⟨v,fun j => Fin.cases (positive_fibers_zero v m hfreq) hfreq j⟩
    have hg : good v := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change 0 ≤ pref v n
        rw [pref_last]
        simp only [hvc, hsum, sub_self, le_refl]
      · change 0 ≤ pref v j.val
        rw [pref_at]
        simp only [hvc]
        exact sub_nonneg.mpr (by exact_mod_cast w.2.1.2 j)
    refine ⟨⟨r,hg⟩, Subtype.ext ?_⟩
    funext i
    exact hvc i

end Reconcile


section Multinomial

open Finset

private def fstFiberEquiv {α : Type*} (β : α → Type*) (j : α) :
    {x : Sigma β // x.1 = j} ≃ β j where
  toFun x := x.2 ▸ x.1.2
  invFun y := ⟨⟨j,y⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨i,x⟩,h⟩
    cases h
    rfl
  right_inv y := rfl

private def packFibers {α β : Type*} {c : β → Type*} (w : α → β)
    (g : ∀ j : β, {x : α // w x = j} ≃ c j) :
    α ≃ Sigma c :=
  (Equiv.sigmaFiberEquiv w).symm.trans (Equiv.sigmaCongrRight g)

private theorem packFibers_apply {α β : Type*} {c : β → Type*} (w : α → β)
    (g : ∀ j : β, {x : α // w x = j} ≃ c j) (x : α) :
    packFibers w g x = ⟨w x,g (w x) ⟨x,rfl⟩⟩ := rfl

private theorem packFibers_injective {α β : Type*} {c : β → Type*} (w : α → β) :
    Function.Injective (packFibers (c := c) w) := by
  intro g h he
  funext j
  apply Equiv.ext
  rintro ⟨x,hx⟩
  subst j
  have hh := congrArg (fun e : α ≃ Sigma c => e x) he
  rw [packFibers_apply, packFibers_apply] at hh
  exact eq_of_heq (Sigma.mk.inj hh).2

private theorem packFibers_surjective {α β : Type*} {c : β → Type*} (w : α → β)
    (e : α ≃ Sigma c) (h : ∀ x, (e x).1 = w x) :
    ∃ g : ∀ j : β, {x : α // w x = j} ≃ c j, packFibers w g = e := by
  let g (j : β) : {x : α // w x = j} ≃ c j :=
    (Equiv.subtypeEquiv e (fun x => by rw [h x])).trans (fstFiberEquiv c j)
  refine ⟨g,?_⟩
  apply Equiv.ext
  intro x
  rw [packFibers_apply]
  change (⟨w x, (h x) ▸ (e x).2⟩ : Sigma c) = e x
  have H {i j : β} (hh : i = j) (y : c i) : (⟨j, hh ▸ y⟩ : Sigma c) = ⟨i,y⟩ := by
    subst j; rfl
  exact H (h x) (e x).2

private theorem raw_multinomial {n : ℕ} {m : Fin n → ℕ}
    (hm : ∑ i : Fin n, (i.val+1)*m i = n) :
    Nat.card (RawWord n m) * (∏ i : Fin (n+1), (freq m i).factorial) = (n+1).factorial := by
  classical
  let β := Fin (n+1)
  let c (j : β) := Fin (freq m j)
  let X := β ≃ Sigma c
  let v (e : X) : RawWord n m :=
    ⟨fun i => (e i).1, fun j => Nat.card_eq_of_equiv_fin
      ((Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (fstFiberEquiv c j))⟩
  have hX : Nat.card X = (n+1).factorial := by
    have hcard : Nat.card (Sigma c) = n+1 := by
      rw [Nat.card_sigma]
      simpa [c, β] using freq_sum m hm
    let e := Finite.equivFinOfCardEq hcard
    change Nat.card (β ≃ Sigma c) = _
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl β) e), Nat.card_perm]
    simp [β]
  have hfiber (w : RawWord n m) :
      Nat.card {e : X // v e = w} = ∏ j : β, (freq m j).factorial := by
    let Y := ∀ j : β, {x : β // w.1 x = j} ≃ c j
    let f (g : Y) : {e : X // v e = w} :=
      ⟨packFibers w.1 g, Subtype.ext (funext fun x => congrArg Sigma.fst (packFibers_apply w.1 g x))⟩
    have hf : Function.Bijective f := by
      constructor
      · intro g h he
        exact packFibers_injective w.1 (congrArg Subtype.val he)
      · rintro ⟨e,he⟩
        have h : ∀ x, (e x).1 = w.1 x := congrFun (congrArg Subtype.val he)
        obtain ⟨g,hg⟩ := packFibers_surjective w.1 e h
        exact ⟨g,Subtype.ext hg⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    change Nat.card (∀ j : β, {x : β // w.1 x = j} ≃ c j) = _
    rw [Nat.card_pi]
    apply prod_congr rfl
    intro j _
    let e := Finite.equivFinOfCardEq (w.2 j)
    rw [Nat.card_congr (Equiv.equivCongr e (Equiv.refl (c j))), Nat.card_perm]
    simp
  have _ : Finite (RawWord n m) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (RawWord n m) := Fintype.ofFinite _
  have hsum : Nat.card X = ∑ w : RawWord n m, Nat.card {e : X // v e = w} := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv v)).symm
  rw [hsum, show (∑ w : RawWord n m, Nat.card {e : X // v e = w}) =
    ∑ _ : RawWord n m, ∏ j : β, (freq m j).factorial from sum_congr rfl (fun w _ => hfiber w)] at hX
  simpa [Nat.card_eq_fintype_card, β] using hX

end Multinomial

theorem refined_count (n : ℕ) (m : Fin n → ℕ)
    (hm : ∑ i : Fin n, (i.val+1)*m i = n) :
    Nat.card {P : Setoid (Fin n) // IsNoncrossing P ∧
        ∀ i : Fin n, blocksOfSize P (i.val+1) = m i} =
      n.factorial / ((n+1-∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) := by
  rw [partitionWord_equiv n m, ← goodRaw_wordSet_card hm]
  have h := raw_multinomial hm
  rw [goodRaw_card hm, Fin.prod_univ_succ] at h
  change (n+1)*Nat.card (GoodRaw n m) *
    ((n+1-∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) = (n+1).factorial at h
  rw [Nat.factorial_succ, mul_assoc] at h
  have he := Nat.mul_left_cancel (Nat.succ_pos n) h
  apply Nat.eq_div_of_mul_eq_left _ he
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun i _ => Nat.factorial_pos _))

end OMA.Aux_mo_338905

theorem OMA.solution : type_of% @OMA.S_mo_338905.main := by
  exact ⟨OMA.Aux_mo_338905.geodesic_equiv, OMA.Aux_mo_338905.refined_count⟩
