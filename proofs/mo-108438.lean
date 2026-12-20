import OMAStatements.S_mo_108438
import Mathlib

-- Problem: mo-108438
-- Upstream: https://mathoverflow.net/questions/108438
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_108438
namespace OMA.Aux_mo_108438

variable {G K : Type} [Group G] [CommRing K]

lemma constant (x : BarCocycle G K 0) (σ : Fin 1 → G) :
    x.1.1 σ = x.1.1 (fun _ => 1) := by
  convert x.1.2 (σ 0) (fun _ => 1) using 2
  funext i
  simp [Subsingleton.elim i (0 : Fin 1)]

def unitC : BarCocycle G K 0 :=
  ⟨⟨fun _ => 1, fun _ _ => rfl⟩, by funext σ; simp [barCoboundary, Fin.sum_univ_two]⟩

lemma avg [Fintype G] (u : Kˣ) (hu : (u : K) = Fintype.card G)
    (k : ℕ) (f : BarCocycle G K (k+1)) :
    ∃ g : BarCochain G K k, barCoboundary g = f.1 := by
  let c {m : ℕ} (a : G) (s : Fin m → G) : Fin (m+1) → G := Fin.cons a s
  refine ⟨⟨fun s => (↑u⁻¹ : K) * ∑ a : G, f.1.1 (c a s), ?_⟩, ?_⟩
  · intro b s
    dsimp only
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft b) (fun a => f.1.1 (c a (fun i => b * s i)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    apply Eq.trans _ (f.1.2 b (c a s))
    apply congrArg f.1.1
    funext i
    cases i using Fin.cases <;> simp [c]
  apply Subtype.ext
  funext s
  have H (a : G) : (∑ i : Fin (k+2), (-1 : K)^i.val * f.1.1 (c a (s ∘ i.succAbove))) =
      f.1.1 s := by
    have h := congrFun f.2 (c a s)
    have E (i : Fin (k+2)) : c a s ∘ i.succ.succAbove = c a (s ∘ i.succAbove) := by
      funext j
      cases j using Fin.cases <;> simp [c, Fin.succ_succAbove_succ]
    have D : c a s ∘ (0 : Fin (k+3)).succAbove = s := by
      funext j
      simp [c]
    simp only [barCoboundary] at h
    rw [Fin.sum_univ_succ] at h
    simp only [D, E, Fin.val_zero, pow_zero,
      one_mul, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib] at h
    exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)).symm
  simp only [barCoboundary]
  have swap (x y : K) : x * ((↑u⁻¹ : K) * y) = (↑u⁻¹ : K) * (x * y) := mul_left_comm _ _ _
  simp only [swap, ← Finset.mul_sum]
  conv_lhs =>
    arg 2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]

lemma castEq (k : ℕ) (x y : ℤ) :
    (x : ZMod (2^k)) = ↑y ↔ (2 : ℤ)^k ∣ x-y := by
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

def A (k : ℕ) : RepRingZ2Mod k → ℤ :=
  Quot.lift (fun x => x.a + x.b) fun _ _ h => h.1

def B (k : ℕ) : RepRingZ2Mod k → ZMod (2^k) :=
  Quot.lift (fun x => ↑x.b) fun _ _ h => (castEq _ _ _).mpr h.2

lemma extQ {k : ℕ} (x y : RepRingZ2Mod k) (h : A k x = A k y)
    (g : B k x = B k y) : x = y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y => exact Quot.sound ⟨h, (castEq k x.b y.b).mp g⟩

lemma projA (k) (x : RepRingZ2Mod (k+1)) : A k (repModProj k x) = A (k+1) x :=
  Quot.inductionOn x fun _ => rfl

lemma projB (k) (x : RepRingZ2Mod (k+1)) : B k (repModProj k x) =
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k)) (B (k+1) x) := by
  induction x using Quot.inductionOn with
  | _ x => simp [repModProj, B]

def coords (x : RepRingZ2Hat) : ℤ × Padic2Int :=
  (A 0 (x.1 0), ⟨fun k => B k (x.1 k), fun k => by rw [← projB, x.2]⟩)

lemma stable (x : RepRingZ2Hat) (k) : A k (x.1 k) = A 0 (x.1 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← projA, x.2, ih]

lemma coordsBij : Function.Bijective coords := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext k
    apply extQ
    · rw [stable, stable y]
      exact congrArg Prod.fst h
    · exact congrArg (fun z : ℤ × Padic2Int => z.2.1 k) h
  rintro ⟨m,z⟩
  let q (k : ℕ) : RepRingZ2Mod k := Quot.mk _ ⟨m - (z.1 k).val, (z.1 k).val⟩
  have ha (k) : A k (q k) = m := sub_add_cancel _ _
  have hb (k) : B k (q k) = z.1 k := by simp [B, q]
  have hc (k) : repModProj k (q (k+1)) = q k := by
    apply extQ
    · rw [projA, ha, ha]
    · rw [projB, hb, hb, z.2]
  exact ⟨⟨q,hc⟩, Prod.ext (ha 0) (Subtype.ext (funext hb))⟩

lemma coordsAdd (x y : RepRingZ2Hat) : coords (x+y) = coords x + coords y := by
  apply Prod.ext
  · change A 0 (x.1 0 + y.1 0) = A 0 (x.1 0) + A 0 (y.1 0)
    generalize x.1 0 = a
    generalize y.1 0 = b
    induction a using Quot.inductionOn with
    | _ a =>
      induction b using Quot.inductionOn with
      | _ b =>
        change a.a + b.a + (a.b + b.b) = a.a + a.b + (b.a + b.b)
        omega
  apply Subtype.ext
  funext k
  change B k (x.1 k + y.1 k) = B k (x.1 k) + B k (y.1 k)
  generalize x.1 k = a
  generalize y.1 k = b
  induction a using Quot.inductionOn with
  | _ a =>
    induction b using Quot.inductionOn with
    | _ b => exact Int.cast_add a.b b.b

lemma inj : Function.Injective repCompletionMap := by
  intro x y h
  have ha : x.a + x.b = y.a + y.b :=
    congrArg (fun z : RepRingZ2Hat => A 0 (z.1 0)) h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |x.b-y.b| (by decide : (1 : ℤ) < 2)
  have hb : (x.b : ZMod (2^k)) = ↑y.b :=
    congrArg (fun z : RepRingZ2Hat => B k (z.1 k)) h
  have := Int.eq_zero_of_abs_lt_dvd ((castEq _ _ _).mp hb) hk
  exact congrArg₂ RepRingZ2.mk (show x.a = y.a by omega) (show x.b = y.b by omega)

lemma diag (f : ℕ → Padic2Int) : ¬ Function.Surjective f := by
  classical
  let step (k : ℕ) (x : ℤ) : ℤ :=
    if (x : ZMod (2^(k+1))) = (f k).1 (k+1) then x + 2^k else x
  let s : ℕ → ℤ := Nat.rec 0 step
  have hs (k) : s (k+1) = step k (s k) := rfl
  have hc (k) : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))
      (s (k+1) : ZMod (2^(k+1))) = (Int.cast (s k) : ZMod (2^k)) := by
    rw [map_intCast, castEq, hs]
    unfold step
    split <;> simp
  intro hf
  obtain ⟨k,h⟩ := hf ⟨fun i => (Int.cast (s i) : ZMod (2^i)), hc⟩
  have e : (f k).1 (k+1) = (Int.cast (s (k+1)) : ZMod (2^(k+1))) :=
    congrArg (fun z : Padic2Int => z.1 (k+1)) h
  rw [hs] at e
  unfold step at e
  split at e
  · rename_i he
    have d := (castEq (k+1) (s k + 2^k) (s k)).mp (e.symm.trans he.symm)
    rw [add_sub_cancel_left] at d
    have l := Int.le_of_dvd (by positivity) d
    rw [pow_succ] at l
    have : (0 : ℤ) < 2^k := by positivity
    omega
  · rename_i he
    exact he e.symm

lemma noSurj (g : RepRingZ2 → RepRingZ2Hat) : ¬ Function.Surjective g := by
  intro h
  obtain ⟨t,ht⟩ := exists_surjective_nat (ℤ × ℤ)
  have ht' : Function.Surjective (fun i => RepRingZ2.mk (t i).1 (t i).2) := by
    rintro ⟨a,b⟩
    obtain ⟨i,hi⟩ := ht (a,b)
    exact ⟨i, by simp [hi]⟩
  have hp : Function.Surjective (Prod.snd : ℤ × Padic2Int → Padic2Int) :=
    fun z => ⟨(0,z),rfl⟩
  exact diag _ (hp.comp (coordsBij.2.comp (h.comp ht')))

end OMA.Aux_mo_108438

open OMA.Aux_mo_108438

theorem OMA.solution : type_of% @OMA.S_mo_108438.main := by
  refine ⟨?_, ?_, ⟨{ toEquiv := Equiv.ofBijective coords coordsBij, map_add' := coordsAdd }⟩, inj, noSurj _, ?_⟩
  · intro G _ _ K _ h
    obtain ⟨u,hu⟩ := h
    refine ⟨avg u hu, ⟨{
      toFun := fun x => x.1.1 (fun _ => 1)
      invFun := fun a => ⟨⟨fun _ => a, fun _ _ => rfl⟩, by
        funext σ
        simp [barCoboundary, Fin.sum_univ_two]⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun s => (constant x s).symm))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }, fun _ => rfl⟩⟩
  · intro n _ K _ _ hn
    rintro ⟨φ,hφ,L⟩
    let G := Multiplicative (ZMod n)
    let e : BarCocycle G K 0 := unitC
    have H (x : BarCocycle G K 0) (j) :
        φ x j = x.1.1 (fun _ => 1) * φ e j :=
      L _ e x (fun s => by simpa [e, unitC] using constant x s) j
    obtain ⟨x,hx⟩ := hφ.2 (fun _ => 1)
    have E (j) : (1 : K) = x.1.1 (fun _ => 1) * φ e j := by
      simpa only [hx] using H x j
    have U : IsUnit (x.1.1 (fun _ => 1)) := IsUnit.of_mul_eq_one _ (E 0).symm
    have : Fact (1 < n) := ⟨hn⟩
    obtain ⟨y,hy⟩ := hφ.2 (fun j => if j = 0 then 1 else 0)
    have eq : φ e 0 = φ e 1 := U.mul_left_cancel ((E 0).symm.trans (E 1))
    have bad : φ y 0 = φ y 1 := by rw [H y 0, H y 1, eq]
    simp [hy] at bad
  · rintro ⟨g,hg⟩
    exact noSurj g hg.2
