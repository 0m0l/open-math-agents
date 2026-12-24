import OMAStatements.S_oeis_a358783

-- Credit: @nixhound
namespace OMA.R_oeis_a358783_R1
open OMA.S_oeis_a358783
open scoped ComplexConjugate


-- For three disjoint diameters a concurrence forces this polynomial to vanish.
def H1 : Prop := ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  D ≠ 0 → (D*a.re-X)^2 + (D*a.im-Y)^2 + X^2 + Y^2 ≠ 2*D^2

-- With a repeated endpoint only the displayed circumcenter can be a triple point.
def H2 : Prop := ∀ (n : ℕ), Odd n → 3 ≤ n → ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ¬ ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  D ≠ 0 → OnCircle n p.1 p.2 (⟨X/D,Y/D⟩ : ℂ) →
    ∃ j < n, (⟨X/D,Y/D⟩ : ℂ) = vertex n j



theorem vertex_pow (n k : ℕ) :
    vertex n k = Complex.exp (2 * Real.pi * Complex.I / n) ^ k := by
  rw [← Complex.exp_nat_mul]
  unfold vertex
  congr 1
  ring

theorem vunit (n k : ℕ) : Complex.normSq (vertex n k) = 1 := by
  rw [Complex.normSq_eq_norm_sq, vertex,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

theorem sum_inj {n : ℕ} (hn : Odd n) (hn' : 3 ≤ n)
    {i j k l : ℕ} (hij : i < j) (hjn : j < n) (hkl : k < l) (hln : l < n)
    (he : vertex n i + vertex n j = vertex n k + vertex n l) : i=k ∧ j=l := by
  let V := vertex n
  have hr := Complex.isPrimitiveRoot_exp n (by omega)
  have vn (t : ℕ) : V t ^ n = 1 := by
    rw [show V t = _ from vertex_pow n t, ← pow_mul, Nat.mul_comm, pow_mul,hr.pow_eq_one,one_pow]
  have vne : V i + V j ≠ 0 := by
    intro hz
    have hh : V i = -V j := by linear_combination hz
    have hpow := congrArg (fun z : ℂ => z ^ n) hh
    simp [hn.neg_pow,vn] at hpow
    norm_num at hpow
  have con (t : ℕ) : V t * conj (V t) = 1 := by
    rw [Complex.mul_conj,show Complex.normSq (V t) = 1 from vunit n t]
    norm_num
  have prod (u v : ℕ) :
      V u * V v * conj (V u + V v) = V u + V v := by
    rw [map_add]
    linear_combination V v * con u + V u * con v
  change V i + V j = V k + V l at he
  have heprod : V i * V j = V k * V l := by
    apply mul_right_cancel₀ (b := conj (V i + V j)) (by simpa only [map_ne_zero] using vne)
    calc
      _ = V i + V j := prod i j
      _ = V k + V l := he
      _ = _ := by rw [he]; exact (prod k l).symm
  have root : (V i - V k)*(V i - V l) = 0 := by
    linear_combination V i * he - heprod
  have vinj {a b : ℕ} (ha : a < n) (hb : b < n) (h : V a = V b) : a=b := by
    apply hr.pow_inj ha hb
    simpa [V,vertex_pow] using h
  rcases mul_eq_zero.mp root with h | h
  · have := vinj (by omega : i<n) (by omega : k<n) (sub_eq_zero.mp h)
    subst k
    exact ⟨rfl,vinj hjn hln (add_left_cancel he)⟩
  · have hi := vinj (by omega : i<n) hln (sub_eq_zero.mp h)
    subst l
    have h' : V j = V k := by linear_combination he
    have := vinj hjn (by omega : k<n) h'
    omega

theorem circle_eq {n i j : ℕ} {z : ℂ} (h : OnCircle n i j z) :
    let s := vertex n i + vertex n j
    (s.re-z.re)^2 + (s.im-z.im)^2 + z.re^2 + z.im^2 = 2 := by
  have hu := vunit n i
  have hv := vunit n j
  rw [Complex.normSq_apply] at hu hv
  change ‖z-(vertex n i+vertex n j)/2‖ = ‖vertex n i-vertex n j‖/2 at h
  have hh := congrArg (fun x : ℝ => x^2) h
  simp only [div_pow, Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im, Complex.div_ofNat_re,Complex.div_ofNat_im] at hh
  simp only [Complex.add_re,Complex.add_im]
  nlinarith only [hh,hu,hv]

theorem noncollinear {a b c z : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e : ∀ s ∈ ({a,b,c} : Finset ℂ),
      (s.re-z.re)^2 + (s.im-z.im)^2 + z.re^2 + z.im^2 = 2) :
    (b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re) ≠ 0 := by
  let u := b-a
  let v := c-a
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hac.symm
  have huv : u ≠ v := by simpa [u,v] using hbc
  have eu : u.re^2+u.im^2 = 2*((z.re-a.re)*u.re+(z.im-a.im)*u.im) := by
    dsimp [u]; linear_combination e b (by simp) - e a (by simp)
  have ev : v.re^2+v.im^2 = 2*((z.re-a.re)*v.re+(z.im-a.im)*v.im) := by
    dsimp [v]; linear_combination e c (by simp) - e a (by simp)
  intro hdet
  have hdet' : u.re*v.im-u.im*v.re=0 := hdet
  obtain ⟨t,htx,hty⟩ : ∃ t : ℝ, v.re=t*u.re ∧ v.im=t*u.im := by
    by_cases h : u.re = 0
    · have h' : u.im ≠ 0 := fun hh => hu (Complex.ext h hh)
      refine ⟨v.im/u.im,?_,by field_simp⟩
      rw [h] at hdet' ⊢
      simp only [zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hdet'
      simp [hdet'.resolve_left h']
    · refine ⟨v.re/u.re,by field_simp,?_⟩
      field_simp
      linarith
  have hu_pos : 0 < u.re^2+u.im^2 := by
    by_contra! h
    exact hu (Complex.ext (by simp only [Complex.zero_re]; nlinarith [sq_nonneg u.im,sq_nonneg u.re])
      (by simp only [Complex.zero_im]; nlinarith [sq_nonneg u.im,sq_nonneg u.re]))
  rw [htx,hty] at ev
  have hf : t*(t-1)*(u.re^2+u.im^2)=0 := by linear_combination ev - t*eu
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hu_pos.ne') with h | h
  · exact hv (Complex.ext (by simpa [h] using htx) (by simpa [h] using hty))
  · have ht : t=1 := by linarith
    exact huv (Complex.ext (by simpa [ht] using htx.symm) (by simpa [ht] using hty.symm))


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358783.main := by
  classical
  intro hd hs n hn hn' z hz
  let F : Set (ℕ × ℕ) := {e | e.1 < e.2 ∧ e.2 < n ∧ OnCircle n e.1 e.2 z}
  change F.ncard ≤ 2
  by_contra! hmany
  have hf : F.Finite := by
    refine ((Set.finite_lt_nat n).prod (Set.finite_lt_nat n)).subset ?_
    intro e he
    exact ⟨he.1.trans he.2.1,he.2.1⟩
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := (Set.two_lt_ncard_iff hf).mp hmany
  have si {e f : ℕ × ℕ} (he : e ∈ F) (hf' : f ∈ F) (hef : e ≠ f) :
      vertex n e.1 + vertex n e.2 ≠ vertex n f.1 + vertex n f.2 := by
    intro heq
    have h := sum_inj hn hn' he.1 he.2.1 hf'.1 hf'.2.1 heq
    exact hef (Prod.ext h.1 h.2)
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b - Complex.normSq a
  let k := Complex.normSq c - Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  have ea := circle_eq hp.2.2
  have eb := circle_eq hq.2.2
  have ec := circle_eq hr.2.2
  let eqn (t : ℂ) := (t.re-z.re)^2 + (t.im-z.im)^2 + z.re^2 + z.im^2 = 2
  change eqn a at ea
  change eqn b at eb
  change eqn c at ec
  have det := noncollinear (si hp hq hpq) (si hp hr hpr) (si hq hr hqr)
    (z := z) (fun t ht => by
      change eqn t
      rcases (by simpa using ht : t=a ∨ t=b ∨ t=c) with h | h | h
      · exact h ▸ ea
      · exact h ▸ eb
      · exact h ▸ ec)
  have dn : D ≠ 0 := mul_ne_zero (by norm_num) det
  have lin₁ : 2*(u.re*z.re+u.im*z.im) = h := by
    dsimp only [u,h,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
    dsimp only [eqn] at ea eb
    linear_combination ea - eb
  have lin₂ : 2*(v.re*z.re+v.im*z.im) = k := by
    dsimp only [v,k,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
    dsimp only [eqn] at ea ec
    linear_combination ea - ec
  have hx : D*z.re = X := by
    dsimp only [D,X]
    linear_combination v.im*lin₁-u.im*lin₂
  have hy : D*z.im = Y := by
    dsimp only [D,Y]
    linear_combination u.re*lin₂-v.re*lin₁
  by_cases hdis : ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup
  · have hh := hd n hn hn' p q r hp.1 hp.2.1 hq.1 hq.2.1 hr.1 hr.2.1 hpq hpr hqr hdis
    apply hh dn
    change (D*a.re-X)^2 + (D*a.im-Y)^2 + X^2 + Y^2 = 2*D^2
    rw [← hx,← hy]
    dsimp only [eqn] at ea
    linear_combination D^2 * ea
  · have heq : (⟨X/D,Y/D⟩ : ℂ) = z := by
      apply Complex.ext
      · exact (div_eq_iff dn).mpr (by rw [← hx,mul_comm])
      · exact (div_eq_iff dn).mpr (by rw [← hy,mul_comm])
    have hh := hs n hn hn' p q r hp.1 hp.2.1 hq.1 hq.2.1 hr.1 hr.2.1 hpq hpr hqr hdis
    obtain ⟨j,hj,hz'⟩ := hh dn (heq.symm ▸ hp.2.2)
    exact hz j hj (heq.symm.trans hz')

end OMA.R_oeis_a358783_R1
