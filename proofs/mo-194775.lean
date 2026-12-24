import OMAStatements.S_mo_194775
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_194775 Function

def Tw {A : Type*} [Group A] (_ : Descent A) := A

theorem ax1 {A : Type*} [Group A] (s : A ≃* A) (a : A) : 1 * a * (s 1)⁻¹ = a := by simp

theorem ax2 {A : Type*} [Group A] (s : A ≃* A) (g h a : A) :
    (g * h) * a * (s (g * h))⁻¹ = g * (h * a * (s h)⁻¹) * (s g)⁻¹ := by simp [mul_assoc]

instance {A : Type*} [Group A] (D : Descent A) : MulAction A (Tw D) where
  smul g a := (g * (show A from a) * (D.σ g)⁻¹ : A)
  one_smul a := ax1 D.σ a
  mul_smul g h a := ax2 D.σ g h a

theorem key {A : Type*} [Group A] (D : Descent A) (g a b : A) :
    g * a = b * D.σ g ↔ g • (show Tw D from a) = (show Tw D from b) :=
  mul_inv_eq_iff_eq_mul.symm

theorem arr {A : Type*} [Group A] (D : Descent A) (a b : A) :
    Nonempty (Arrows D a b) ↔ (show Tw D from b) ∈ MulAction.orbit A (show Tw D from a) :=
  ⟨fun ⟨g, h⟩ => ⟨g, (key D g a b).1 h⟩, fun ⟨g, h⟩ => ⟨g, (key D g a b).2 h⟩⟩

theorem part1_ex {A : Type*} [Group A] [Finite A] (D : Descent A) :
    ∃ n : ℕ, Nonempty (Forms D (Fin n)) := by
  haveI : Finite (Tw D) := inferInstanceAs (Finite A)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (MulAction.orbitRel A (Tw D)))
  refine ⟨n, ⟨⟨fun i => (e.symm i).out, fun _ => isOfFinOrder_of_finite _, ?_, ?_⟩⟩⟩
  · intro a _
    refine ⟨e (Quotient.mk _ (show Tw D from a)), (arr D _ _).2 ?_⟩
    rw [Equiv.symm_apply_apply]
    exact (MulAction.orbitRel A (Tw D)).symm
      (Quotient.mk_out (s := MulAction.orbitRel A (Tw D)) (show Tw D from a))
  · intro i j h
    have h1 := (arr D _ _).1 h
    have h2 : (Quotient.mk (MulAction.orbitRel A (Tw D)) (e.symm j).out) =
      Quotient.mk _ (e.symm i).out := Quotient.sound h1
    rw [Quotient.out_eq, Quotient.out_eq] at h2
    exact (e.symm.injective h2).symm

theorem part1_mass {A : Type*} [Group A] [Finite A] (D : Descent A)
    {I : Type*} [Fintype I] (R : Forms D I) : mass D R = 1 := by
  haveI : Finite (Tw D) := inferInstanceAs (Finite A)
  have hA : (Nat.card A : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 : ∀ i, (Nat.card (Arrows D (R.rep i) (R.rep i)) : ℚ)⁻¹ =
      (Nat.card (MulAction.orbit A (show Tw D from R.rep i)) : ℚ) / Nat.card A := by
    intro i
    have e1 : Nat.card (Arrows D (R.rep i) (R.rep i)) =
        Nat.card (MulAction.stabilizer A (show Tw D from R.rep i)) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g => key D g _ _)
    have e2 : Nat.card (MulAction.orbit A (show Tw D from R.rep i)) *
        Nat.card (MulAction.stabilizer A (show Tw D from R.rep i)) = Nat.card A := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup A _)
    rw [e1, ← e2]
    have h3 : (Nat.card (MulAction.orbit A (show Tw D from R.rep i)) : ℚ) ≠ 0 := by
      intro h; apply hA; rw [← e2]; push_cast; rw [h, zero_mul]
    have h4 : (Nat.card (MulAction.stabilizer A (show Tw D from R.rep i)) : ℚ) ≠ 0 := by
      intro h; apply hA; rw [← e2]; push_cast; rw [h, mul_zero]
    push_cast
    field_simp
  have h2 : Nat.card (Σ i, MulAction.orbit A (show Tw D from R.rep i)) = Nat.card A := by
    refine Nat.card_congr (Equiv.ofBijective (fun x => (show A from x.2.1)) ⟨?_, ?_⟩)
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
      have h' : x = y := h
      subst h'
      have : i = j := by
        apply R.unique
        rw [arr, ← MulAction.orbit_eq_iff.2 hx, MulAction.orbit_eq_iff.2 hy]
        exact MulAction.mem_orbit_self _
      subst this
      rfl
    · intro a
      obtain ⟨i, hi⟩ := R.covers a (isOfFinOrder_of_finite _)
      exact ⟨⟨i, a, (arr D _ _).1 hi⟩, rfl⟩
  unfold mass
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, div_eq_one_iff_eq hA, ← h2,
    Nat.card_sigma]
  push_cast
  rfl

theorem build {G : Type} [CommGroup G] (s : G →* G) (m : ℕ) (hm : 0 < m)
    (hs : ∀ x, s^[m] x = x) (a b : ℕ) (hb : 0 < b) (r : Fin a → G)
    (hc : Nat.card {g // s g = g} = b) (cov : ∀ x, ∃ i g, g * r i = x * s g)
    (uniq : ∀ i j g, g * r i = r j * s g → i = j) :
    ∃ (G : Type) (_ : CommGroup G) (D : Descent G) (R : Forms D (Fin a)),
      ∀ i, Nat.card (Arrows D (R.rep i) (R.rep i)) = b := by
  have bij : Bijective s := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨?_, fun x => ⟨s^[k] x, ?_⟩⟩
    · intro x y h
      rw [← hs x, ← hs y, iterate_succ_apply, iterate_succ_apply, h]
    · rw [← iterate_succ_apply' s k x, hs]
  let D : Descent G := ⟨m, hm, MulEquiv.ofBijective s bij, 1, map_one _, fun g => by
    rw [one_mul, inv_one, mul_one]; exact hs g⟩
  have desc : ∀ x, descends D x := by
    intro x
    have it : ∀ k y, (fun y => x * s y)^[k] y = (fun y => x * s y)^[k] 1 * s^[k] y := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [iterate_succ_apply', ih y, iterate_succ_apply', iterate_succ_apply', map_mul, mul_assoc]
    have hN : s ((fun y => x * s y)^[m] 1) = (fun y => x * s y)^[m] 1 := by
      have h1 := iterate_succ_apply' (fun y => x * s y) m 1
      rw [iterate_succ_apply, it m, hs] at h1
      simp only [map_one, mul_one] at h1
      rw [mul_comm] at h1
      exact (mul_left_cancel h1).symm
    let H : Subgroup G := s.eqLocus (MonoidHom.id G)
    haveI : Finite H := Nat.finite_of_card_ne_zero (by
      show Nat.card {g // s g = g} ≠ 0
      omega)
    have := MonoidHom.isOfFinOrder H.subtype (isOfFinOrder_of_finite (⟨_, hN⟩ : H))
    show IsOfFinOrder (((fun y => x * s y)^[m]) 1 * 1)
    rw [mul_one]
    exact this
  refine ⟨G, inferInstance, D, ⟨r, fun i => desc _, fun x _ => ?_, fun i j ⟨g, h⟩ => uniq i j g h⟩, ?_⟩
  · obtain ⟨i, g, h⟩ := cov x
    exact ⟨i, ⟨g, h⟩⟩
  · intro i
    rw [← hc]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    show g * r i = r i * s g ↔ s g = g
    rw [mul_comm, mul_right_inj, eq_comm]

def per (M : Type) [AddCommGroup M] (n : ℕ) : AddSubgroup (ℕ → M) where
  carrier := {v | (∀ i, v (i + n) = v i) ∧ ∑ i ∈ Finset.range n, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun i => by simp [h1, h3], by simp [Finset.sum_add_distrib, h2, h4]⟩
  neg_mem' := by
    rintro v ⟨h1, h2⟩
    exact ⟨fun i => by simp [h1], by simp [h2]⟩

theorem sum_shift {M : Type} [AddCommGroup M] {n : ℕ} {v : ℕ → M} (h : ∀ i, v (i + n) = v i) :
    ∑ i ∈ Finset.range n, v (i + 1) = ∑ i ∈ Finset.range n, v i := by
  have h1 := Finset.sum_range_succ v n
  rw [Finset.sum_range_succ', ← h 0, zero_add] at h1
  exact add_right_cancel h1

def sh (M : Type) [AddCommGroup M] (n : ℕ) : per M n →+ per M n where
  toFun v := ⟨fun i => v.1 (i + 1), fun i => by
    show v.1 (i + n + 1) = _
    rw [add_right_comm]; exact v.2.1 _, by rw [sum_shift v.2.1]; exact v.2.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sh_iter {M : Type} [AddCommGroup M] {n : ℕ} (k : ℕ) (v : per M n) (i : ℕ) :
    ((sh M n)^[k] v).1 i = v.1 (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    show ((sh M n)^[k] v).1 (i + 1) = _
    rw [ih, show i + 1 + k = i + (k + 1) by omega]

theorem per_mul {M : Type} [AddCommGroup M] {n : ℕ} (k : ℕ) (v : per M n) (i : ℕ) :
    v.1 (i + n * k) = v.1 i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, v.2.1, ih]

theorem prim {M : Type} [AddCommGroup M] {n : ℕ} (v : per M n) :
    ∃ g : ℕ → M, (∀ i, g (i + n) = g i) ∧ ∀ i, g (i + 1) = g i + v.1 i := by
  refine ⟨fun i => ∑ j ∈ Finset.range i, v.1 j, fun i => ?_, fun i => Finset.sum_range_succ _ _⟩
  induction i with
  | zero => simpa using v.2.2
  | succ i ih =>
    simp only at ih ⊢
    rw [add_right_comm, Finset.sum_range_succ, ih, Finset.sum_range_succ, v.2.1]

theorem solve {M : Type} [AddCommGroup M] {n : ℕ} (v : per M n) (g : ℕ → M)
    (h1 : ∀ i, g (i + n) = g i) (h2 : ∀ i, g (i + 1) = g i + v.1 i) (c : M)
    (hc : ∑ i ∈ Finset.range n, g i = n • c) : ∃ h : per M n, h + v = sh M n h := by
  refine ⟨⟨fun i => g i - c, fun i => by simp [h1], by simp [hc]⟩, ?_⟩
  ext i
  show g i - c + v.1 i = g (i + 1) - c
  rw [h2]; abel

theorem const {M : Type} {g : ℕ → M} (h : ∀ i, g (i + 1) = g i) (i : ℕ) : g i = g 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [h, ih]

theorem fix_iff {M : Type} [AddCommGroup M] {n : ℕ} (v : per M n) (h : sh M n v = v) :
    ∃ c : M, n • c = 0 ∧ ∀ i, v.1 i = c := by
  have h1 := const (g := v.1) (fun i => congrFun (congrArg Subtype.val h) i)
  refine ⟨v.1 0, ?_, h1⟩
  have := v.2.2
  rw [Finset.sum_congr rfl fun i _ => h1 i] at this
  simpa using this

def sp (a : ℕ) (t : ℤ) (i : ℕ) : ℤ := if a ∣ i then t else 0

theorem sp_per (a : ℕ) (t : ℤ) (i : ℕ) : sp a t (i + a) = sp a t i := by simp [sp]

theorem sp_sum (a : ℕ) (ha : 0 < a) (t : ℤ) : ∑ i ∈ Finset.range a, sp a t i = t := by
  rw [Finset.sum_eq_single 0]
  · simp [sp]
  · intro i hi h0
    have : ¬ a ∣ i := fun h => h0 (Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.1 hi))
    simp [sp, this]
  · intro h; simp at h; omega

def rp (a : ℕ) (t : ℤ) : per ℤ a :=
  ⟨fun i => sp a t (i + 1) - sp a t i, fun i => by
    show sp a t (i + a + 1) - sp a t (i + a) = _
    rw [add_right_comm, sp_per, sp_per], by
    rw [Finset.sum_sub_distrib, sum_shift (sp_per a t), sub_self]⟩

theorem root (b : ℕ) (hb : 0 < b) (x : Additive ℂˣ) : ∃ c : Additive ℂˣ, x = b • c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : ℂˣ) : ℂ) hb
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hb.ne'] at hz
    exact (Additive.toMul x).ne_zero hz.symm
  refine ⟨Additive.ofMul (Units.mk0 z h0), ?_⟩
  apply Additive.toMul.injective
  ext
  simp [hz]

theorem fixcard (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.card {g : per ℤ a × per (Additive ℂˣ) b // (sh _ _ g.1, sh _ _ g.2) = g} = b := by
  haveI : NeZero b := ⟨hb.ne'⟩
  have : Nat.card (rootsOfUnity b ℂ) = b := Complex.card_rootsOfUnity b
  refine Eq.trans ?_ this
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨(0, ⟨fun _ => Additive.ofMul u.1,
    fun _ => rfl, ?_⟩), ?_⟩) ⟨?_, ?_⟩)
  · rw [Finset.sum_const, Finset.card_range, ← ofMul_pow, (mem_rootsOfUnity b u.1).1 u.2]; rfl
  · rfl
  · intro u w h
    have := congrFun (congrArg (fun x => x.1.2.1) h) 0
    exact Subtype.ext this
  · rintro ⟨⟨v, w⟩, h⟩
    obtain ⟨c, hc, hv⟩ := fix_iff v (congrArg Prod.fst h)
    obtain ⟨d, hd, hw⟩ := fix_iff w (congrArg Prod.snd h)
    have hc0 : c = 0 := by
      rcases smul_eq_zero.1 hc with h | h
      · omega
      · exact h
    refine ⟨⟨Additive.toMul d, (mem_rootsOfUnity b _).2 hd⟩, ?_⟩
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
    · exact (hc0 ▸ hv i).symm
    · exact (hw i).symm

theorem part2_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ (G : Type) (_ : CommGroup G) (D : Descent G) (R : Forms D (Fin a)),
      ∀ i, Nat.card (Arrows D (R.rep i) (R.rep i)) = b := by
  let s : per ℤ a × per (Additive ℂˣ) b →+ per ℤ a × per (Additive ℂˣ) b :=
    AddMonoidHom.prodMap (sh _ _) (sh _ _)
  refine build (G := Multiplicative (per ℤ a × per (Additive ℂˣ) b))
    (AddMonoidHom.toMultiplicative s) (a * b) (Nat.mul_pos ha hb) ?_ a b hb
    (fun i => Multiplicative.ofAdd (rp a i.val, 0)) (fixcard a b ha hb) ?_ ?_
  · intro x
    have h : ∀ (k : ℕ) (x : per ℤ a × per (Additive ℂˣ) b),
        s^[k] x = ((sh _ _)^[k] x.1, (sh _ _)^[k] x.2) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [iterate_succ_apply, ih]; rfl
    refine (h (a * b) x).trans (Prod.ext (Subtype.ext (funext fun i => ?_))
      (Subtype.ext (funext fun i => ?_)))
    · exact (sh_iter _ _ _).trans (per_mul _ _ _)
    · refine (sh_iter _ _ _).trans ?_
      rw [mul_comm]; exact per_mul _ _ _
  · rintro ⟨v, w⟩
    obtain ⟨g, g1, g2⟩ := prim (-v)
    obtain ⟨k, k1, k2⟩ := prim (-w)
    obtain ⟨d, hd⟩ := root b hb (∑ i ∈ Finset.range b, k i)
    obtain ⟨y, hy⟩ := solve _ k k1 k2 d hd
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    set S := ∑ i ∈ Finset.range a, g i with hS
    have hn := Int.emod_nonneg (-S) ha'.ne'
    have hl := Int.emod_lt_of_pos (-S) ha'
    have ht : (((-S) % a).toNat : ℤ) = (-S) % a := Int.toNat_of_nonneg hn
    obtain ⟨x, hx⟩ := solve (-v + rp a ((-S) % a)) (fun i => g i + sp a ((-S) % a) i)
      (fun i => by simp only [g1, sp_per])
      (fun i => by
        show g (i + 1) + _ = g i + _ + ((-v).1 i + (sp a _ (i + 1) - sp a _ i))
        rw [g2]; ring) (-((-S) / a)) (by
        rw [Finset.sum_add_distrib, sp_sum a ha, ← hS]
        have := Int.emod_add_mul_ediv (-S) a
        simp only [nsmul_eq_mul]
        linarith)
    refine ⟨⟨((-S) % a).toNat, by omega⟩, Multiplicative.ofAdd (x, y), ?_⟩
    show ((x, y) + (rp a (((-S) % a).toNat : ℤ), 0) : per ℤ a × per (Additive ℂˣ) b)
      = (v, w) + (sh _ _ x, sh _ _ y)
    rw [ht, ← hx, ← hy]
    refine Prod.ext ?_ ?_
    · show x + _ = v + (x + (-v + _)); abel
    · show y + 0 = w + (y + -w); abel
  · intro i j g h
    have h1 : g.1 + rp a i.val = rp a j.val + sh _ _ g.1 := congrArg Prod.fst h
    have h2 := const (g := fun n => g.1.1 n + sp a j.val n - sp a i.val n) (fun n => by
      have : g.1.1 n + (sp a i.val (n + 1) - sp a i.val n) =
        (sp a j.val (n + 1) - sp a j.val n) + g.1.1 (n + 1) :=
          congrFun (congrArg Subtype.val h1) n
      show g.1.1 (n + 1) + _ - _ = _
      linarith)
    have h3 : ∑ n ∈ Finset.range a, (g.1.1 n + sp a j.val n - sp a i.val n) =
        ∑ n ∈ Finset.range a, (g.1.1 0 + sp a j.val 0 - sp a i.val 0) :=
      Finset.sum_congr rfl fun n _ => h2 n
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, g.1.2.2, sp_sum a ha, sp_sum a ha,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add] at h3
    have h4 : (a : ℤ) ∣ (j.val : ℤ) - i.val := ⟨_, h3⟩
    have h5 := (Nat.modEq_iff_dvd.2 h4)
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h5 i.2 j.2)

theorem part2_zero (b : ℕ) :
    ∃ (G : Type) (_ : CommGroup G) (D : Descent G) (R : Forms D (Fin 0)),
      ∀ i, Nat.card (Arrows D (R.rep i) (R.rep i)) = b := by
  let D : Descent (Multiplicative ℤ) := ⟨2, by norm_num, MulEquiv.refl _, Multiplicative.ofAdd 1,
    rfl, fun g => by simp⟩
  refine ⟨Multiplicative ℤ, inferInstance, D, ⟨Fin.elim0, fun i => i.elim0, ?_,
    fun i => i.elim0⟩, fun i => i.elim0⟩
  intro x hx
  exfalso
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  have h' : (n : ℤ) • ((Multiplicative.toAdd x + (Multiplicative.toAdd x + 0)) + 1) = 0 := by
    rw [natCast_zsmul]; exact h
  rcases smul_eq_zero.1 h' with h | h <;> omega

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_194775.main := by
  refine ⟨fun D => ⟨part1_ex D, fun R => part1_mass D R⟩, fun a b hb => ?_⟩
  obtain ⟨G, i, D, R, h⟩ : ∃ (G : Type) (_ : CommGroup G) (D : OMA.S_mo_194775.Descent G)
      (R : OMA.S_mo_194775.Forms D (Fin a)),
      ∀ i, Nat.card (OMA.S_mo_194775.Arrows D (R.rep i) (R.rep i)) = b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact part2_zero b
    · exact part2_pos a b ha hb
  have hm : OMA.S_mo_194775.mass D R = (a : ℚ) / b := by
    unfold OMA.S_mo_194775.mass
    rw [Finset.sum_congr rfl fun i _ => by rw [h i]]
    simp [div_eq_mul_inv]
  refine ⟨G, i, D, R, fun hab => ?_, h, hm⟩
  by_contra hf
  haveI := not_infinite_iff_finite.1 hf
  have h1 := part1_mass D R
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hm, div_eq_one_iff_eq hb'] at h1
  exact hab (by exact_mod_cast h1)
