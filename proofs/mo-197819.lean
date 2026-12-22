import OMAStatements.S_mo_197819

open OMA.S_mo_197819
open scoped ContDiff Topology BigOperators
open Set

namespace OMA.P_mo_197819

def mkS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (h : ContDiff ℝ ∞ f) : Smooth E := ⟨f,h⟩

lemma cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Smooth E) :
    ContDiff ℝ ∞ (f : E → ℝ) := f.property

lemma cda (f : Smooth ℝ) (n : ℕ) (p : ℝ) : ContDiffAt ℝ n (f : ℝ → ℝ) p :=
  ((cd f).of_le (mod_cast le_top)).contDiffAt

lemma jetCont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (p : E) (v : Fin n → E) :
    Continuous (fun f : Smooth E => iteratedFDeriv ℝ n (f : E → ℝ) p v) := by
  have h : Continuous (jetMap (E := E) n) := continuous_iInf_dom continuous_induced_dom
  exact (continuous_eval_const v).comp ((continuous_eval_const p).comp h)

lemma closedFirst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    IsClosed (firstVanishing p v : Set (Smooth E)) := by
  have h0 : Continuous (fun f : Smooth E => f p) := by
    simpa using jetCont 0 p (fun _ => v)
  have h1 : Continuous (fun f : Smooth E => fderiv ℝ (f : E → ℝ) p v) := by
    simpa using jetCont 1 p (fun _ => v)
  exact (isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)

lemma shiftJet (p : ℝ) (g : Smooth ℝ) (n : ℕ) :
    derivative (n+1) (mkS (fun x : ℝ => x-p) (by fun_prop) * g) p =
      (n+1 : ℝ) * derivative n g p := by
  change iteratedDeriv (n+1) (fun x => (x-p)*g x) p = _
  rw [iteratedDeriv_fun_mul (by fun_prop) (cda g _ _)]
  have h (i : ℕ) : iteratedDeriv i (fun x : ℝ => x-p) p = if i=1 then 1 else 0 := by
    cases i with
    | zero => simp
    | succ i =>
      rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)]
      simp [iteratedDeriv_fun_id, iteratedDeriv_const]
  simp only [h]
  rw [Finset.sum_eq_single 1]
  · simp [derivative, Nat.choose_one_right]
  · intro b hb hne
    simp [hne]
  · simp

lemma pureJet (I : Ideal (Smooth ℝ)) (p : ℝ) (n : ℕ)
    (h : p ∉ vanishingSet I n) :
    ∃ g ∈ I, (∀ i < n, derivative i g p = 0) ∧ derivative n g p ≠ 0 := by
  classical
  induction n with
  | zero =>
    simp only [vanishingSet, mem_setOf_eq, not_forall] at h
    obtain ⟨g,hg,i,hi,hne⟩ := h
    have : i = 0 := by omega
    subst i
    exact ⟨g,hg,by simp,hne⟩
  | succ n ih =>
    by_cases hp : p ∈ vanishingSet I n
    · simp only [vanishingSet, mem_setOf_eq, not_forall] at h
      obtain ⟨g,hg,i,hi,hne⟩ := h
      have he : i = n+1 := by
        by_contra hn
        exact hne (hp g hg i (by omega))
      subst i
      exact ⟨g,hg,fun j hj => hp g hg j (by omega),hne⟩
    · obtain ⟨g,hg,hlo,hne⟩ := ih hp
      let a := mkS (fun x : ℝ => x-p) (by fun_prop)
      refine ⟨a*g,I.mul_mem_left a hg,?_,?_⟩
      · intro i hi
        cases i with
        | zero => change (p-p)*g p = 0; ring
        | succ i =>
          change derivative (i+1) (mkS (fun x : ℝ => x-p) (by fun_prop) * g) p = 0
          rw [shiftJet,hlo i (by omega),mul_zero]
      · change derivative (n+1) (mkS (fun x : ℝ => x-p) (by fun_prop) * g) p ≠ 0
        rw [shiftJet]
        exact mul_ne_zero (by positivity) hne

lemma addJet (a b : Smooth ℝ) (i : ℕ) (p : ℝ) :
    derivative i (a+b) p = derivative i a p + derivative i b p :=
  iteratedDeriv_add (cda a i p) (cda b i p)

lemma scaleJet (c : ℝ) (g : Smooth ℝ) (i : ℕ) (p : ℝ) :
    derivative i (mkS (fun _ : ℝ => c) contDiff_const * g) p = c * derivative i g p :=
  iteratedDeriv_const_mul_field c (g : ℝ → ℝ)

lemma interp (I : Ideal (Smooth ℝ)) (f : Smooth ℝ)
    (h : ∀ n p, p ∈ vanishingSet I n → ∀ i ≤ n, derivative i f p = 0)
    (p : ℝ) (n : ℕ) : ∃ g ∈ I, ∀ i ≤ n, derivative i f p = derivative i g p := by
  classical
  induction n with
  | zero =>
    by_cases hp : p ∈ vanishingSet I 0
    · exact ⟨0,I.zero_mem,by intro i hi; have := h 0 p hp i hi; simpa [this,derivative]⟩
    · obtain ⟨g,hg,_,hn⟩ := pureJet I p 0 hp
      let c := derivative 0 f p / derivative 0 g p
      refine ⟨mkS (fun _ : ℝ => c) contDiff_const * g,I.mul_mem_left _ hg,?_⟩
      intro i hi
      have : i=0 := by omega
      subst i
      rw [scaleJet]
      dsimp [c]
      field_simp
  | succ n ih =>
    obtain ⟨g,hg,hm⟩ := ih
    by_cases hp : p ∈ vanishingSet I (n+1)
    · exact ⟨g,hg,fun i hi => (h _ p hp i hi).trans (hp g hg i hi).symm⟩
    · obtain ⟨b,hb,hlo,hn⟩ := pureJet I p (n+1) hp
      let c := (derivative (n+1) f p - derivative (n+1) g p) / derivative (n+1) b p
      refine ⟨g + mkS (fun _ : ℝ => c) contDiff_const * b,I.add_mem hg (I.mul_mem_left _ hb),?_⟩
      intro i hi
      rw [addJet,scaleJet]
      by_cases he : i = n+1
      · subst i
        dsimp [c]
        field_simp
        <;> ring
      · rw [hlo i (by omega),mul_zero,add_zero,hm i (by omega)]

lemma cubicDeriv (p : ℝ) : deriv (fun x : ℝ => x^2*(x-1)) p = 2*p*(p-1)+p^2 := by
  rw [deriv_fun_mul (by fun_prop) (by fun_prop),deriv_pow_field]
  simp [deriv_sub_const]

lemma linHigh (L : (ℝ × ℝ) →L[ℝ] ℝ) (n : ℕ) (p : ℝ × ℝ) (v : Fin (n+2) → ℝ × ℝ) :
    iteratedFDeriv ℝ (n+2) (L : ℝ × ℝ → ℝ) p v = 0 := by
  rw [iteratedFDeriv_succ_apply_right]
  have he : fderiv ℝ (L : ℝ × ℝ → ℝ) = fun _ => L := by funext x; exact L.fderiv
  rw [he]
  rw [iteratedFDeriv_succ_const]
  rfl

end OMA.P_mo_197819

open OMA.P_mo_197819

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_197819.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro w I hI
    refine ⟨fun n => ?_,fun f => ?_⟩
    · have he : vanishingSet I n = ⋂ (f : Smooth ℝ) (_ : f ∈ I) (i : ℕ) (_ : i ≤ n),
          {p | derivative i f p = 0} := by ext p; simp [vanishingSet]
      rw [he]
      repeat apply isClosed_iInter; intro
      exact isClosed_eq (ContDiff.continuous_iteratedDeriv _ (cd _) (mod_cast le_top)) continuous_const
    · refine ⟨fun hf n p hp i hi => hp f hf i hi,fun h => ?_⟩
      change f ∈ (I : Set (Smooth ℝ))
      rw [← hI.closure_eq]
      exact (w I f).2 (interp I f h)
  · let I := firstVanishing (0 : ℝ) 1 ⊓ firstVanishing 1 0
    refine ⟨I,(closedFirst 0 1).inter (closedFirst 1 0),?_⟩
    let g := mkS (fun x : ℝ => x^2*(x-1)) (by fun_prop)
    have hg : g ∈ I := by
      change ((0:ℝ)^2*(0-1)=0 ∧ fderiv ℝ (fun x : ℝ => x^2*(x-1)) 0 1=0) ∧
        ((1:ℝ)^2*(1-1)=0 ∧ fderiv ℝ (fun x : ℝ => x^2*(x-1)) 1 0=0)
      rw [fderiv_apply_one_eq_deriv,cubicDeriv]
      norm_num
    intro X n hX
    have hx (p : ℝ) (hp : p ∈ X) : p=0 ∨ p=1 := by
      have hh := (hX g).1 hg p hp 0 (Nat.zero_le _)
      change p^2*(p-1)=0 at hh
      rcases mul_eq_zero.mp hh with h|h
      · left; nlinarith
      · right; linarith
    cases n with
    | zero =>
      let f := mkS (fun x : ℝ => x*(x-1)) (by fun_prop)
      have hf := (hX f).2 (by
        intro p hp i hi
        have : i=0 := by omega
        subst i
        change p*(p-1)=0
        rcases hx p hp with h|h <;> simp [h])
      change (_ ∧ fderiv ℝ (fun x : ℝ => x*(x-1)) 0 1=0) ∧ _ at hf
      rw [fderiv_apply_one_eq_deriv,deriv_fun_mul (by fun_prop) (by fun_prop)] at hf
      simpa [deriv_sub_const] using hf.1.2
    | succ n =>
      have hx0 (p : ℝ) (hp : p ∈ X) : p=0 := by
        rcases hx p hp with h|h
        · exact h
        · subst p
          have hh := (hX g).1 hg 1 hp 1 (by omega)
          change iteratedDeriv 1 (fun x : ℝ => x^2*(x-1)) 1 = 0 at hh
          rw [iteratedDeriv_one] at hh
          rw [cubicDeriv] at hh
          norm_num at hh
      let f := mkS (fun x : ℝ => (0:ℝ)) contDiff_const
      let b := mkS (fun x : ℝ => x^(n+2)) (by fun_prop)
      have hb := (hX b).2 (by
        intro p hp i hi
        rw [hx0 p hp]
        change iteratedDeriv i (fun x : ℝ => x^(n+2)) 0 = 0
        rw [iteratedDeriv_fun_pow_zero]
        simp [show i ≠ n+2 by omega])
      have hh : (1:ℝ)^(n+2)=0 := hb.2.1
      simpa using hh
  · let L := ContinuousLinearMap.fst ℝ ℝ ℝ
    let M := L - ContinuousLinearMap.snd ℝ ℝ ℝ
    let f := mkS (L : ℝ × ℝ → ℝ) L.contDiff
    let g := mkS (M : ℝ × ℝ → ℝ) M.contDiff
    let b := mkS (fun x : ℝ × ℝ => x.1*x.1) (by fun_prop)
    let I := firstVanishing (0 : ℝ × ℝ) (1,1)
    refine ⟨I,closedFirst _ _,?_⟩
    have hg : g ∈ I := by
      change M 0 = 0 ∧ fderiv ℝ (M : ℝ × ℝ → ℝ) 0 (1,1)=0
      rw [M.fderiv]
      simp [M,L]
    have hb : b ∈ I := by
      change (0:ℝ)*0 = 0 ∧ fderiv ℝ (fun x : ℝ × ℝ => x.1*x.1) 0 (1,1)=0
      rw [fderiv_fun_mul (by fun_prop) (by fun_prop)]
      simp
    intro S hS
    have hf := (hS f).2 (by
      intro pj hp
      obtain ⟨p,⟨n,j⟩⟩ := pj
      cases n with
      | zero =>
        have hh := (hS b).1 hb _ hp
        change p.1*p.1=0 at hh
        change p.1=0
        nlinarith
      | succ n =>
        cases n with
        | zero =>
          have hh := (hS g).1 hg _ hp
          change iteratedFDeriv ℝ 1 (M : ℝ × ℝ → ℝ) p (fun i => if j i = 0 then (1,0) else (0,1)) = 0 at hh
          rw [iteratedFDeriv_one_apply,M.fderiv] at hh
          split at hh <;> norm_num [M,L] at hh
        | succ n =>
          exact linHigh L n p _)
    have hh : fderiv ℝ (L : ℝ × ℝ → ℝ) 0 (1,1)=0 := hf.2
    rw [L.fderiv] at hh
    norm_num [L] at hh
