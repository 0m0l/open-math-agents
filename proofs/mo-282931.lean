import OMAStatements.S_mo_282931

open OMA.S_mo_282931

namespace OMA.P_mo_282931

def X : V := (1,0,0,0)
def Y : V := (0,1,0,0)
def Z : V := (0,0,1,0)
def W : V := (0,0,0,1)
def B (v : V) : V := (0,0,v.2.1,v.2.2.1)
def C (v : V) : V := (0,0,0,v.2.1)

lemma coord (u : V) : engelCoordinates (engelMatrix u) = u := by
  simp [engelCoordinates, engelMatrix]

lemma em_cont : Continuous engelMatrix := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [engelMatrix] <;> fun_prop

set_option maxHeartbeats 2000000 in
lemma obstruction (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (f : V ≃ A) (hf : ContDiff ℂ 2 f) (hg : DifferentiableAt ℂ f.symm (f 0))
    (hm : ∀ u v : V, f (engelMul u v) = f u + f v + f u * f v) : False := by
  have right0 (u : V) : engelMul u 0 = u := by simp [engelMul]
  have f0 : f 0 = 0 := by
    obtain ⟨u, hu⟩ := f.surjective 0
    simpa [right0, hu] using (hm u 0).symm
  let F := fderiv ℂ f 0
  let G := fderiv ℂ f.symm (f 0)
  have hF : HasFDerivAt f F 0 := (hf.differentiable (by norm_num) 0).hasFDerivAt
  have hG : HasFDerivAt f.symm G (f 0) := hg.hasFDerivAt
  have hGF : G.comp F = ContinuousLinearMap.id ℂ V := by
    have h := hG.comp 0 hF
    simp only [Function.comp_def, Equiv.symm_apply_apply] at h
    exact h.unique (hasFDerivAt_id (𝕜 := ℂ) 0)
  have hFG : F.comp G = ContinuousLinearMap.id ℂ A := by
    have h := (show HasFDerivAt f F (f.symm (f 0)) by simpa using hF).comp (f 0) hG
    simp only [Function.comp_def, Equiv.apply_symm_apply] at h
    exact h.unique (hasFDerivAt_id (𝕜 := ℂ) (f 0))
  have Finj : Function.Injective F := by
    intro v w h
    have hh (v : V) : G (F v) = v := congrArg (fun L : V →L[ℂ] V => L v) hGF
    rw [← hh v, ← hh w, h]
  have Fsurj : Function.Surjective F := by
    intro a
    exact ⟨G a, congrArg (fun L : A →L[ℂ] A => L a) hFG⟩
  have curve (v : V) : HasDerivAt (fun t : ℂ => f (t • v)) (F v) 0 := by
    have h := (hasDerivAt_id' (𝕜 := ℂ) (x := 0)).smul_const v
    simpa [Function.comp_def] using hF.comp_hasDerivAt_of_eq 0 h (by simp)
  have dmul {g h : ℂ → A} {g' h' : A}
      (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0) :
      HasDerivAt (fun t => g t * h t) (g 0 * h' + g' * h 0) 0 := by
    have k := ((ContinuousLinearMap.mul ℂ A).isBoundedBilinearMap.hasFDerivAt
      (g 0,h 0)).comp_hasDerivAt 0 (hg.prodMk hh)
    simpa [Function.comp_def] using k
  have dl {g : ℂ → A} {g' : A} (hg : HasDerivAt g g' 0) (a : A) :
      HasDerivAt (fun t => a * g t) (a*g') 0 := by
    simpa using dmul (hasDerivAt_const (x := (0 : ℂ)) a) hg
  have dr {g : ℂ → A} {g' : A} (hg : HasDerivAt g g' 0) (a : A) :
      HasDerivAt (fun t => g t * a) (g'*a) 0 := by
    simpa using dmul hg (hasDerivAt_const (x := (0 : ℂ)) a)
  have lin (a : A) (v w : V) (h : ∀ t : ℂ,
      a + f (t • v) + a * f (t • v) = f (t • w) + a + f (t • w) * a) :
      F v + a * F v = F w + F w * a := by
    have h₁ := ((hasDerivAt_const (x := (0 : ℂ)) a).add (curve v)).add (dl (curve v) a)
    have h₂ := ((curve w).add (hasDerivAt_const (x := (0 : ℂ)) a)).add (dr (curve w) a)
    have he : (fun t : ℂ => a + f (t • v) + a * f (t • v)) =
      (fun t : ℂ => f (t • w) + a + f (t • w) * a) := funext h
    change HasDerivAt (fun t : ℂ => a + f (t • v) + a * f (t • v)) _ 0 at h₁
    rw [he] at h₁
    simpa using h₁.unique h₂
  have action (s : ℂ) (v : V) :
      F v + f (s • X) * F v =
        F v + s • F (B v) + (s^2/2) • F (C v) +
        (F v + s • F (B v) + (s^2/2) • F (C v)) * f (s • X) := by
    have he (t : ℂ) : engelMul (s • X) (t • v) =
        engelMul (t • (v + s • B v + (s^2/2) • C v)) (s • X) := by
      simp [engelMul, X, B, C, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] <;> ring <;> simp
    have k := lin (f (s • X)) v (v + s • B v + (s^2/2) • C v)
      (fun t => by rw [← hm, he, hm])
    simpa only [map_add, map_smul] using k
  let x := F X
  let y := F Y
  let z := F Z
  let w := F W
  have adj (v : V) : x * F v = F (B v) + F v * x := by
    have p : HasDerivAt (fun s : ℂ => F v + s • F (B v) + (s^2/2) • F (C v)) (F (B v)) 0 := by
      have h := (((hasDerivAt_const (x := (0 : ℂ)) (F v)).add
        ((hasDerivAt_id' (𝕜 := ℂ) (x := 0)).smul_const (F (B v)))).add
        ((((hasDerivAt_id' (𝕜 := ℂ) (x := 0)).pow 2).div_const 2).smul_const (F (C v))))
      norm_num [Pi.add_def, Pi.pow_apply] at h
      exact h
    have h₁ := (hasDerivAt_const (x := (0 : ℂ)) (F v)).add (dr (curve X) (F v))
    have h₂ := p.add (dmul p (curve X))
    have he := funext (fun s : ℂ => action s v)
    change HasDerivAt (fun s : ℂ => F v + f (s • X) * F v) _ 0 at h₁
    rw [he] at h₁
    simpa [x, f0, add_comm] using h₁.unique h₂
  have comm (u v : V) (hu : u.1 = 0) (hv : v.1 = 0) : F u * F v = F v * F u := by
    have h (s : ℂ) : f (s • u) * F v = F v * f (s • u) := by
      have k := lin (f (s • u)) v v (fun t => by
        rw [← hm, ← hm]
        simp [engelMul, Prod.smul_mk, smul_eq_mul, hu, hv, add_comm])
      exact add_left_cancel k
    have h₁ := dr (curve u) (F v)
    have h₂ := dl (curve u) (F v)
    rw [funext h] at h₁
    exact h₁.unique h₂
  have hxy : x*y = z + y*x := adj Y
  have hxz : x*z = w + z*x := adj Z
  have hxw : x*w = w*x := by simpa [w, show B W = 0 from rfl] using adj W
  have hyz : y*z = z*y := comm Y Z rfl rfl
  have hyw : y*w = w*y := comm Y W rfl rfl
  have wne : w ≠ 0 := by
    intro h
    have := Finj (show F W = F 0 by simpa [w] using h)
    simp [W] at this
  have zne : z ≠ 0 := by
    intro h
    simp [h] at hxz
    exact wne hxz.symm
  have cx (a : A) (ha : x*a = a*x) : ∃ r s : ℂ, a = r • x + s • w := by
    obtain ⟨v, rfl⟩ := Fsurj a
    have hb : F (B v) = F 0 := by
      rw [map_zero]
      have k := adj v
      rw [ha] at k
      exact add_right_cancel (show F (B v) + F v * x = 0 + F v * x by rw [← k, zero_add])
    have hv := Finj hb
    have h₂ : v.2.1 = 0 := congrArg (fun u : V => u.2.2.1) hv
    have h₃ : v.2.2.1 = 0 := congrArg (fun u : V => u.2.2.2) hv
    refine ⟨v.1, v.2.2.2, ?_⟩
    have e : v = v.1 • X + v.2.2.2 • W := by
      ext <;> simp [X,W,h₂,h₃]
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg F e
  have noEig (a b : A) (hb : b ≠ 0) (r : ℂ) (h : a*b = r • b) : r = 0 := by
    by_contra hr
    let c := (-r⁻¹) • a
    have hc : c*b = -b := by simp [c, smul_mul_assoc, h, smul_smul, hr]
    obtain ⟨u, hu⟩ := f.surjective c
    have inv : engelMul (engelInv u) u = 0 := by
      ext <;> simp [engelInv, engelMul] <;> ring
    have k := hm (engelInv u) u
    rw [inv, f0, hu] at k
    have kk := congrArg (fun d : A => d*b) k
    simp [add_mul, mul_assoc, hc, hb] at kk
  obtain ⟨r,s,hs⟩ := cx (x*x) (by rw [mul_assoc])
  have k₁ : (x*x)*z - z*(x*x) = r • w := by
    rw [hs]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    have hwz : w*z = z*w := comm W Z rfl rfl
    rw [hwz, hxz, smul_add]; abel
  have k₂ : (x*x)*z - z*(x*x) = x*w + w*x := by
    rw [show w = x*z-z*x by rw [hxz]; abel]
    noncomm_ring
  have kr : x*w = (r/2) • w := by
    have k := k₁.symm.trans k₂
    rw [← hxw, ← two_smul ℂ] at k
    have kk := congrArg (fun a : A => (2:ℂ)⁻¹ • a) k
    simpa [smul_smul, div_eq_mul_inv, mul_comm] using kk.symm
  have hr := noEig x w wne (r/2) kr
  have hr' : r = 0 := by linear_combination 2 * hr
  simp [hr'] at hs kr
  have k₃ : x*z + z*x = 0 := by
    rw [show x*z+z*x = (x*x)*y-y*(x*x) by
      rw [show z = x*y-y*x by rw [hxy]; abel]; noncomm_ring]
    rw [hs, smul_mul_assoc, mul_smul_comm, hyw]; abel
  obtain ⟨p,q,hp⟩ := cx (x*y+y*x) (by
    apply sub_eq_zero.mp
    rw [show x*(x*y+y*x)-(x*y+y*x)*x = x*z+z*x by
      rw [show z = x*y-y*x by rw [hxy]; abel]; noncomm_ring, k₃])
  have k₄ : y*z = (p/2) • z := by
    have k : (x*y+y*x)*y-y*(x*y+y*x) = z*y+y*z := by
      rw [show z = x*y-y*x by rw [hxy]; abel]; noncomm_ring
    rw [hp] at k
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← hyw, hxy, smul_add, hyz] at k
    have kk : p • z = (2:ℂ) • (y*z) := by
      rw [two_smul, hyz]
      abel_nf at k ⊢
      exact k
    have l := congrArg (fun a : A => (2:ℂ)⁻¹ • a) kk
    simpa [smul_smul, div_eq_mul_inv, mul_comm] using l.symm
  have hpp := noEig y z zne (p/2) k₄
  have hp' : p = 0 := by linear_combination 2 * hpp
  simp [hp'] at hp k₄
  have hwyy : w*y = 0 := by
    have k : x*(y*z) - (y*z)*x = z*z + y*w := by
      rw [show w = x*z-z*x by rw [hxz]; abel, show z = x*y-y*x by rw [hxy]; abel]
      noncomm_ring
    have zz : z*z = 0 := by
      have k : (x*z+z*x)*y-y*(x*z+z*x) = z*z+z*z := by
        calc
          _ = x*(z*y-y*z)+(x*y-y*x)*z+z*(x*y-y*x)+(z*y-y*z)*x := by noncomm_ring
          _ = _ := by rw [← hyz, sub_self, hxy]; simp
      rw [k₃, zero_mul, mul_zero, sub_zero, ← two_smul ℂ] at k
      exact (smul_eq_zero.mp k.symm).resolve_left (by norm_num)
    rw [k₄, mul_zero, zero_mul, sub_zero, zz, zero_add, hyw] at k
    exact k.symm
  have xyx : x*y*x = 0 := by
    have e := congrArg (fun a : A => x*a) hp
    rw [mul_add, ← mul_assoc, ← mul_assoc, hs, smul_mul_assoc, hwyy, smul_zero, zero_add,
      mul_smul_comm, kr, smul_zero] at e
    exact e
  apply wne
  rw [show w = x*z-z*x by rw [hxz]; abel, show z = x*y-y*x by rw [hxy]; abel]
  have e : x*x*y = 0 := by rw [hs, smul_mul_assoc, hwyy, smul_zero]
  have ee : y*(x*x) = 0 := by rw [hs, mul_smul_comm, hyw, hwyy, smul_zero]
  calc
    x*(x*y-y*x)-(x*y-y*x)*x = x*x*y - (x*y*x + x*y*x) + y*(x*x) := by noncomm_ring
    _ = 0 := by rw [e, ee, xyx]; simp

end OMA.P_mo_282931

open OMA.P_mo_282931

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_282931.main := by
  have hinj : Function.Injective engelMatrix := by
    intro u v h
    simpa only [coord] using congrArg engelCoordinates h
  have hr : Set.range engelMatrix = {m | engelMatrix (engelCoordinates m) = m} := by
    ext m
    constructor
    · rintro ⟨u,rfl⟩
      simp [coord]
    · intro h
      exact ⟨engelCoordinates m,h⟩
  refine ⟨hinj, ?_, ?_, hr, ?_, isConnected_range em_cont, ?_, ?_, obstruction⟩
  · intro u v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [engelMatrix, engelMul, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · intro u i j
    fin_cases i <;> fin_cases j <;> simp [engelMatrix]
  · rw [hr]
    apply isClosed_eq _ continuous_id
    apply em_cont.comp
    unfold engelCoordinates
    fun_prop
  · intro u v w
    ext <;> simp [engelMul] <;> ring
  · intro u
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [engelMul, engelInv] <;> ring
