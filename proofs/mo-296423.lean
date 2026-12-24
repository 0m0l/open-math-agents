import OMAStatements.S_mo_296423
import Mathlib

open scoped BigOperators

namespace OMA.Mo296423Aux

open OMA.S_mo_296423

universe u

variable {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}

private def fromGenerators (M : GradedModule G) {k : ℕ} (deg : Fin k → ℤ)
    (v : Fin k → M.carrier) (hv : ∀ i, M.homog (deg i) (v i)) :
    GradedHom (twistDirectSum G (fun i => -deg i)) M := by
  letI := M.addCommGroup
  refine ⟨fun c => ∑ i, M.smul (c i) (v i), ?_, ?_, ?_⟩
  · intro x y
    change (∑ i, M.smul (x i + y i) (v i)) =
      (∑ i, M.smul (x i) (v i)) + ∑ i, M.smul (y i) (v i)
    simp only [M.add_smul]
    exact Finset.sum_add_distrib
  · intro a x
    let A : M.carrier →+ M.carrier := AddMonoidHom.mk' (M.smul a) (M.smul_add a)
    change (∑ i, M.smul (a * x i) (v i)) = A (∑ i, M.smul (x i) (v i))
    rw [map_sum]
    simp only [M.mul_smul, A, AddMonoidHom.mk'_apply]
  · intro d x hx
    have step (i : Fin k) : M.homog d (M.smul (x i) (v i)) := by
      have hh := M.homog_smul (hx i) (hv i)
      change M.homog (d + -deg i + deg i) _ at hh
      simpa only [add_assoc, neg_add_cancel, add_zero] using hh
    generalize (Finset.univ : Finset (Fin k)) = t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact M.homog_zero d
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact M.homog_add (step i) ih

private lemma mixed (M : GradedModule G) (hM : IsFinGen M) :
    ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M),
      IsGradedSurj f := by
  obtain ⟨k, deg, v, hv, hs⟩ := hM
  refine ⟨k, fun i => -deg i, fromGenerators M deg v hv, ?_⟩
  intro d m hm
  obtain ⟨c, hc, he⟩ := hs d m hm
  exact ⟨c, fun i => by simpa only [sub_eq_add_neg] using hc i, he.symm⟩

private lemma projOfEventual {P M : GradedModule G} {f : GradedHom P M}
    (h : IsEventuallySurj f) : IsProjSurj f := by
  obtain ⟨d₀, hd₀⟩ := h
  intro j d m hm
  have hp (e : ℕ) : G.homog (e : ℤ) (G.gen j ^ e) := by
    induction e with
    | zero => simpa using G.homog_one
    | succ e ih =>
      simpa only [pow_succ, Nat.cast_succ] using G.homog_mul ih (G.gen_deg j)
  let e := (d₀ - d).toNat
  have he : d₀ ≤ d + (e : ℤ) := by
    dsimp [e]
    omega
  have hh : M.homog (d + (e : ℤ)) (M.smul (G.gen j ^ e) m) := by
    simpa only [add_comm (e : ℤ) d] using M.homog_smul (hp e) hm
  obtain ⟨p, hp', hfp⟩ := hd₀ _ he _ hh
  exact ⟨e, p, hp', hfp⟩

private def word (r : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => Fin (r + 1) × word r t

private instance wordFinite (t : ℕ) : Fintype (word r t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih => exact @instFintypeProd _ _ inferInstance ih

private def monomial (G : StdGradedRing S r) : (t : ℕ) → word r t → S
  | 0, _ => 1
  | t + 1, (j, w) => monomial G t w * G.gen j

private lemma monomial_homog (t : ℕ) (w : word r t) :
    G.homog (t : ℤ) (monomial G t w) := by
  induction t with
  | zero => exact G.homog_one
  | succ t ih =>
    obtain ⟨j, w⟩ := w
    simpa only [Nat.cast_succ, monomial] using G.homog_mul (ih w) (G.gen_deg j)

private lemma factor (t d : ℕ) (s : S) (hs : G.homog ((d : ℤ) + (t : ℤ)) s) :
    ∃ c : word r t → S, (∀ w, G.homog (d : ℤ) (c w)) ∧
      s = ∑ w, c w * monomial G t w := by
  classical
  induction t generalizing s with
  | zero =>
    exact ⟨fun _ => s, fun _ => by simpa using hs, by
      change s = ∑ _ : Unit, s * 1
      simp⟩
  | succ t ih =>
    obtain ⟨a, ha, hsa⟩ := G.gen_deg1 (d + t) s (by
      simpa only [Nat.cast_add, Nat.cast_succ, add_assoc] using hs)
    choose c hc hca using fun j => ih (a j) (by simpa only [Nat.cast_add] using ha j)
    refine ⟨fun w => c w.1 w.2, fun w => hc w.1 w.2, ?_⟩
    change s = ∑ w : Fin (r + 1) × word r t, c w.1 w.2 * (monomial G t w.2 * G.gen w.1)
    rw [hsa, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [hca j, Finset.sum_mul]
    simp only [mul_assoc]

private lemma ringHomogSum {ι : Type*} (d : ℤ) (a : ι → S) (t : Finset ι)
    (h : ∀ i, G.homog d (a i)) : G.homog d (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using G.homog_zero d
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact G.homog_add (h i) ih

private lemma uniform (k : ℕ) (n : Fin k → ℤ) (N : ℤ) (hN : ∀ i, N ≤ n i) :
    ∃ (K : ℕ)
      (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
      IsEventuallySurj g ∧ IsProjSurj g := by
  classical
  let t (i : Fin k) := (n i - N).toNat
  have ht (i : Fin k) : (t i : ℤ) = n i - N := Int.toNat_of_nonneg (sub_nonneg.mpr (hN i))
  let I := Σ i : Fin k, word r (t i)
  let K := Fintype.card I
  let E : I ≃ Fin K := Fintype.equivFin I
  let g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n) :=
    { toFun := fun x i => ∑ w, x (E ⟨i, w⟩) * monomial G (t i) w
      map_add := by
        intro x y
        funext i
        change (∑ w, (x (E ⟨i, w⟩) + y (E ⟨i, w⟩)) * monomial G (t i) w) = _
        simp only [add_mul, Finset.sum_add_distrib]
        rfl
      map_smul := by
        intro a x
        funext i
        change (∑ w, (a * x (E ⟨i, w⟩)) * monomial G (t i) w) =
          a * ∑ w, x (E ⟨i, w⟩) * monomial G (t i) w
        simp only [Finset.mul_sum, mul_assoc]
      map_homog := by
        intro d x hx i
        apply ringHomogSum
        intro w
        have h := G.homog_mul (hx (E ⟨i, w⟩)) (monomial_homog (G := G) (t i) w)
        change G.homog (d + N + (t i : ℤ)) _ at h
        rwa [ht i, show d + N + (n i - N) = d + n i by omega] at h }
  have hg : IsEventuallySurj g := by
    refine ⟨-N, ?_⟩
    intro d hd m hm
    let D := (d + N).toNat
    have hD : (D : ℤ) = d + N := Int.toNat_of_nonneg (by omega)
    have h (i : Fin k) : G.homog ((D : ℤ) + (t i : ℤ)) (m i) := by
      rw [hD, ht i, show d + N + (n i - N) = d + n i by omega]
      exact hm i
    choose c hc he using fun i => factor (t i) D (m i) (h i)
    let coeff (a : I) := c a.1 a.2
    refine ⟨fun j => coeff (E.symm j), ?_, ?_⟩
    · intro j
      change G.homog (d + N) (coeff (E.symm j))
      rw [← hD]
      exact hc _ _
    · funext i
      change (∑ w, coeff (E.symm (E ⟨i, w⟩)) * monomial G (t i) w) = m i
      simpa only [Equiv.symm_apply_apply] using (he i).symm
  exact ⟨K, g, hg, projOfEventual hg⟩

private lemma single (M : GradedModule G) (hM : IsFinGen M) :
    ∃ (N : ℤ) (K : ℕ)
      (h : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M),
      IsEventuallySurj h ∧ IsProjSurj h := by
  classical
  obtain ⟨k, n, f, hf⟩ := mixed M hM
  let N := -(∑ i, |n i|)
  have hN (i : Fin k) : N ≤ n i := by
    have hi : |n i| ≤ ∑ j, |n j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (n j)) (Finset.mem_univ i)
    exact (neg_le_neg hi).trans (neg_abs_le (n i))
  obtain ⟨K, g, hg, _⟩ := uniform (G := G) k n N hN
  let h : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M :=
    { toFun := fun x => f.toFun (g.toFun x)
      map_add := fun x y => (congrArg f.toFun (g.map_add x y)).trans (f.map_add _ _)
      map_smul := fun a x => (congrArg f.toFun (g.map_smul a x)).trans (f.map_smul _ _)
      map_homog := fun hx => f.map_homog (g.map_homog hx) }
  have hh : IsEventuallySurj h := by
    obtain ⟨d₀, hg⟩ := hg
    refine ⟨d₀, ?_⟩
    intro d hd m hm
    obtain ⟨q, hq, hfq⟩ := hf d m hm
    obtain ⟨p, hp, hgp⟩ := hg d hd q hq
    exact ⟨p, hp, (congrArg f.toFun hgp).trans hfq⟩
  exact ⟨N, K, h, hh, projOfEventual hh⟩

private lemma sharp (hne : (1 : S) ≠ 0) (N : ℤ) (K : ℕ)
    (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
      (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1))) :
    ¬ IsGradedSurj f := by
  classical
  intro hf
  let F : (Fin K → S) →+ (Fin 2 → S) := AddMonoidHom.mk' f.toFun f.map_add
  have hN : 1 ≤ N := by
    by_contra hn
    let y : Fin 2 → S := Pi.single 1 1
    have hy : (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)).homog (-1) y := by
      intro i
      fin_cases i
      · exact G.homog_zero _
      · simpa [y] using G.homog_one
    obtain ⟨p, hp, hfp⟩ := hf (-1) y hy
    change (Fin K → S) at p
    have hz : p = 0 := by
      funext i
      exact G.homog_neg_eq_zero (show -1 + N < 0 by omega) (hp i)
    change F p = y at hfp
    rw [hz, map_zero] at hfp
    apply hne
    simpa [y] using (congrFun hfp 1).symm
  let b (i : Fin K) : Fin K → S := Pi.single i 1
  have hb (i : Fin K) : F (b i) 0 = 0 := by
    have hi : (twistDirectSum G (fun _ : Fin K => N)).homog (-N) (b i) := by
      intro j
      change G.homog (-N + N) (b i j)
      rw [neg_add_cancel]
      by_cases h : j = i
      · subst j
        simpa [b] using G.homog_one
      · simpa [b, Pi.single_eq_of_ne h] using G.homog_zero 0
    have hh := f.map_homog hi (0 : Fin 2)
    change G.homog (-N + 0) (F (b i) 0) at hh
    exact G.homog_neg_eq_zero (by omega) hh
  have hz (x : Fin K → S) : F x 0 = 0 := by
    let v (i : Fin K) : Fin K → S := fun j => x i * b i j
    have hx : (∑ i, v i) = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [v, b]
      · intro i _ hij
        simp [v, b, Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
    have hv (i : Fin K) : F (v i) 0 = 0 := by
      have hh := congrFun (f.map_smul (x i) (b i)) (0 : Fin 2)
      change F (v i) 0 = x i * F (b i) 0 at hh
      rw [hh, hb, mul_zero]
    rw [← hx, map_sum, Finset.sum_apply]
    simp only [hv, Finset.sum_const_zero]
  let y : Fin 2 → S := Pi.single 0 1
  have hy : (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1)).homog 0 y := by
    intro i
    fin_cases i
    · simpa [y] using G.homog_one
    · exact G.homog_zero _
  obtain ⟨p, _, hfp⟩ := hf 0 y hy
  change (Fin K → S) at p
  have hh : F p 0 = y 0 := congrFun hfp 0
  rw [hz] at hh
  apply hne
  simpa [y] using hh.symm

end OMA.Mo296423Aux

open OMA.Mo296423Aux in
theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S _ r G
  exact ⟨mixed, uniform, single, sharp⟩
