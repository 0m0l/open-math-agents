import OMAStatements.S_mo_468894
import Mathlib

-- Problem: mo-468894
-- Upstream: https://mathoverflow.net/questions/468894
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_468894
namespace OMA.Aux_mo_468894

lemma bounds {D x y : ℤ} (hd : IsNegDisc D) (h : IsQuadUnit D (x,y)) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
  simp only [IsQuadUnit, qNorm] at h
  have hn : 1 ≤ discNorm D := by
    unfold discNorm
    unfold IsNegDisc at hd
    split <;> omega
  have ht : discTrace D = 0 ∨ discTrace D = 1 := by
    unfold discTrace
    split <;> simp
  have hs : x*x + y*y ≤ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg y)
    rcases ht with ht|ht <;> rw [ht] at h <;> nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  constructor <;> constructor <;> by_contra! hh <;> nlinarith [sq_nonneg x, sq_nonneg y]

lemma classify {D : ℤ} (hd : IsNegDisc D) (hl : D < -4) (u : ℤ × ℤ) :
    IsQuadUnit D u ↔ (u = (1,0) ∨ u = (-1,0)) := by
  obtain ⟨x,y⟩ := u
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := bounds hd h
    have hn : 2 ≤ discNorm D := by
      unfold discNorm
      unfold IsNegDisc at hd
      split <;> omega
    simp only [IsQuadUnit, qNorm] at h
    unfold discTrace at h
    interval_cases x <;> interval_cases y <;> simp at h ⊢ <;> (try split at h) <;> omega
  · rintro (h|h) <;> rw [h] <;> simp [IsQuadUnit, qNorm]

lemma rigid {D : ℤ} (hd : IsNegDisc D) (N : ℕ) (hn : 4 ≤ N)
    (u v : ℤ × ℤ) (h : IsQuadUnit D u) (hne : u ≠ (1,0))
    (hc : qCongrMod N (qMul D u v) v) : ¬ HasExactOrderMod N v := by
  obtain ⟨x,y⟩ := u
  obtain ⟨a,b⟩ := v
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩⟩ := bounds hd h
  simp only [IsQuadUnit, qNorm] at h
  simp only [qCongrMod, qMul] at hc
  intro ho
  by_cases hy : y = 0
  · subst y
    simp at h
    have hx : x = -1 := by
      interval_cases x <;> simp_all
    subst x
    apply ho.2 2 (by decide) (by omega)
    simp [qCongrMod, qScale]
    constructor
    · convert! dvd_neg.mpr hc.1 using 1; ring
    · convert! dvd_neg.mpr hc.2 using 1; ring
  have hd3 : D ≤ -3 := by unfold IsNegDisc at hd; omega
  have hn1 : discNorm D = 1 := by
    by_contra hh
    have hl : D < -4 := by unfold discNorm at hh; split at hh <;> omega
    have hu := (classify hd hl (x,y)).mp h
    simp [hy] at hu
  let k := 2 - 2*x - discTrace D*y
  have hk : 1 ≤ k ∧ k ≤ 3 := by
    unfold k
    rw [hn1] at h
    unfold discTrace at *
    split <;> rename_i ht <;> simp [ht] at h <;>
      interval_cases x <;> interval_cases y <;> norm_num at *
  apply ho.2 k.toNat (by omega) (by omega)
  simp only [qCongrMod, qScale, sub_zero, Int.toNat_of_nonneg (show 0 ≤ k by omega)]
  unfold k
  constructor
  · convert! dvd_add (dvd_mul_of_dvd_right hc.1 (x-1+discTrace D*y))
      (dvd_mul_of_dvd_right hc.2 (discNorm D*y)) using 1
    linear_combination -a * h
  · convert! dvd_sub (dvd_mul_of_dvd_right hc.2 (x-1))
      (dvd_mul_of_dvd_right hc.1 y) using 1
    linear_combination -b * h

abbrev ringData (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.mul_add

lemma freeCard (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (hf : ∀ g : G, ∀ x : X, g • x = x → g = 1) :
    Fintype.card G ∣ Fintype.card X := by
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) ] at h
  · have he : MulAction.fixedBy X (1 : G) = Set.univ := by
      ext x
      simp
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => show x ∈ MulAction.fixedBy X (1 : G) ↔ x ∈ (Set.univ : Set X) by rw [he])), Fintype.card_congr (Equiv.Set.univ X)] at h
    rw [h]
    exact dvd_mul_left _ _
  · intro g _ hg
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => hg (hf g x x.property)⟩

end OMA.Aux_mo_468894
open OMA.Aux_mo_468894

theorem OMA.solution : type_of% @OMA.S_mo_468894.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hd
    refine ⟨?_, ?_, classify hd, ?_, ?_, ?_, ?_, rigid hd⟩
    · intros
      simp only [qNorm, qMul]
      ring
    · intro u h
      simp only [IsQuadUnit, qNorm] at h
      simp only [qMul, qConj, Prod.mk.injEq]
      constructor
      · linear_combination h
      · ring
    · rintro rfl ⟨x,y⟩
      constructor
      · intro h
        obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := bounds hd h
        interval_cases x <;> interval_cases y <;> revert h <;> unfold IsQuadUnit <;> decide
      · rintro (h|h|h|h) <;> rw [h] <;> unfold IsQuadUnit <;> decide
    · rintro rfl ⟨x,y⟩
      constructor
      · intro h
        obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := bounds hd h
        interval_cases x <;> interval_cases y <;> revert h <;> unfold IsQuadUnit <;> decide
      · rintro (h|h|h|h|h|h) <;> rw [h] <;> unfold IsQuadUnit <;> decide
    · rintro N hn ⟨x,y⟩ h ⟨hx,hy⟩
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := bounds hd h
      change (N : ℤ) ∣ x - 1 at hx
      change (N : ℤ) ∣ y - 0 at hy
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx (by omega)
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hy (by omega)
      exact Prod.ext (show x = 1 by omega) (show y = 0 by omega)
    · exact ⟨(-1,0), by simp [IsQuadUnit, qNorm], by decide, by unfold qCongrMod; decide⟩
  · refine ⟨(-1,1), (1,1), by unfold IsQuadUnit; decide, by decide, by unfold qCongrMod; decide,
      by decide, ?_⟩
    intro k hk hk'
    interval_cases k <;> unfold qCongrMod <;> decide
  · rintro D a b c ⟨ha,hc,hl,hu,_,rfl,_⟩
    nlinarith [mul_nonneg (show 0 ≤ a+b by omega) (sub_nonneg.mpr hu)]
  · decide +kernel
  · decide
  · intro R i hi E phi x y h
    let := ringData R
    change i*i = -1 at hi
    change y*y = x*x*x + -1*x + 0 at h
    change i*y*(i*y) = -x * -x * -x + -1 * -x + 0 ∧ (- -x, i*(i*y)) = (x,-y)
    constructor
    · rw [mul_mul_mul_comm, hi, h]
      ring
    · rw [← mul_assoc, hi]
      simp
  · intro R z hz E psi
    let := ringData R
    change z*z + z + 1 = 0 at hz
    have hz3 : z*z*z = 1 := by linear_combination (z-1)*hz
    constructor
    · intro x y h
      change y*y = x*x*x + 0*x + 1 at h
      change y*y = z*x*(z*x)*(z*x) + 0*(z*x) + 1 ∧ (z*(z*(z*x)),y) = (x,y)
      rw [h, mul_mul_mul_comm z x z x, mul_mul_mul_comm (z*z) (x*x) z x, hz3,
        ← mul_assoc z z (z*x), ← mul_assoc (z*z) z x, hz3]
      simp
    · change (1 : R.Carrier)*1 = 0*0*0 + 0*0 + 1 ∧ (z*0,(1 : R.Carrier)) = (0,1)
      simp
  · intro α β _ _ G e m i X f ng he hm hi ha hl hin nx hf hid hact hfree
    let A := {g // g ∈ G}
    let B := {x // x ∈ X}
    let : Mul A := ⟨fun g k => ⟨m g k, hm _ g.property _ k.property⟩⟩
    let : Inv A := ⟨fun g => ⟨i g, hi _ g.property⟩⟩
    let : One A := ⟨⟨e,he⟩⟩
    let : Group A := Group.ofLeftAxioms
      (fun g k l => Subtype.ext (ha _ g.property _ k.property _ l.property))
      (fun g => Subtype.ext (hl _ g.property))
      (fun g => Subtype.ext (hin _ g.property))
    let : MulAction A B :=
      { smul := fun g x => ⟨f g x, hf _ g.property _ x.property⟩
        one_smul := fun x => Subtype.ext (hid _ x.property)
        mul_smul := fun g k x => Subtype.ext (hact _ g.property _ k.property _ x.property) }
    let : Fintype A := Fintype.ofFinset G.toFinset (fun _ => List.mem_toFinset)
    let : Fintype B := Fintype.ofFinset X.toFinset (fun _ => List.mem_toFinset)
    have h := freeCard A B (fun g x hx =>
      Subtype.ext (hfree _ g.property _ x.property (congrArg Subtype.val hx)))
    have ca : Fintype.card A = G.toFinset.card := Fintype.card_ofFinset _ _
    have cb : Fintype.card B = X.toFinset.card := Fintype.card_ofFinset _ _
    rwa [ca, cb, List.toFinset_card_of_nodup ng, List.toFinset_card_of_nodup nx] at h
  · decide +kernel
