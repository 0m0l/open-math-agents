import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Tactic

/-!
Use integral numerators of reflections preserving the diagonal form
with coefficients 135, 5 and 27. The numerator squares to p² times the
identity. After removing the triple gcd, changing signs makes one
reflected coordinate a unit modulo p. This certifies a decrease of the
triple gcd for the primes with an explicit reflection below.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

private theorem prime_cast_dvd_mul {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  simpa only [Int.natCast_dvd] using hp.dvd_mul.mp h

private theorem choose_signs {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    {a b c r s t : ℤ} (hprim : a.natAbs.gcd (b.natAbs.gcd c.natAbs) = 1)
    (hr : ¬ (p : ℤ) ∣ r) (hs : ¬ (p : ℤ) ∣ s) (ht : ¬ (p : ℤ) ∣ t) :
    ∃ i j k : ℤ, (i = -1 ∨ i = 1) ∧ (j = -1 ∨ j = 1) ∧ (k = -1 ∨ k = 1) ∧
      ¬ (p : ℤ) ∣ r*(i*a) + s*(j*b) + t*(k*c) := by
  by_contra hnone
  have fails (i j k : ℤ) (hi : i = -1 ∨ i = 1) (hj : j = -1 ∨ j = 1)
      (hk : k = -1 ∨ k = 1) : (p : ℤ) ∣ r*(i*a) + s*(j*b) + t*(k*c) := by
    by_contra hh
    exact hnone ⟨i,j,k,hi,hj,hk,hh⟩
  have hbase := fails 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  have ha := fails (-1) 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  have hb := fails 1 (-1) 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have hc := fails 1 1 (-1) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have notTwo : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ)) hp₂) (by exact_mod_cast h)
  have cancel {R A : ℤ} (hR : ¬ (p : ℤ) ∣ R)
      (h : (p : ℤ) ∣ 2*(R*A)) : (p : ℤ) ∣ A :=
    (prime_cast_dvd_mul hp ((prime_cast_dvd_mul hp h).resolve_left notTwo)).resolve_left hR
  have hpa : (p : ℤ) ∣ a := by
    apply cancel hr
    rw [show 2*(r*a) = (r*(1*a) + s*(1*b) + t*(1*c)) -
      (r*((-1)*a) + s*(1*b) + t*(1*c)) by ring]
    exact dvd_sub hbase ha
  have hpb : (p : ℤ) ∣ b := by
    apply cancel hs
    rw [show 2*(s*b) = (r*(1*a) + s*(1*b) + t*(1*c)) -
      (r*(1*a) + s*((-1)*b) + t*(1*c)) by ring]
    exact dvd_sub hbase hb
  have hpc : (p : ℤ) ∣ c := by
    apply cancel ht
    rw [show 2*(t*c) = (r*(1*a) + s*(1*b) + t*(1*c)) -
      (r*(1*a) + s*(1*b) + t*((-1)*c)) by ring]
    exact dvd_sub hbase hc
  have hg := Nat.dvd_gcd (Int.natCast_dvd.mp hpa)
    (Nat.dvd_gcd (Int.natCast_dvd.mp hpb) (Int.natCast_dvd.mp hpc))
  rw [hprim] at hg
  exact hp.not_dvd_one hg

private theorem factors_odd {a b : ℤ} (h : (a*b)%2 = 1) : a%2=1 ∧ b%2=1 := by
  constructor
  · by_contra! hne
    have hzero : a%2=0 := by omega
    rw [Int.mul_emod, hzero, zero_mul] at h
    norm_num at h
  · by_contra! hne
    have hzero : b%2=0 := by omega
    rw [Int.mul_emod, hzero, mul_zero] at h
    norm_num at h

private theorem product_odd {a b : ℤ} (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1 := by
  rw [Int.mul_emod, ha, hb] <;> decide

set_option maxHeartbeats 800000 in
private theorem reflection_descends
    {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=1)
    (hdiv : p ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs))
    {m x y z r s t : ℤ} (hm : m ≠ 0)
    (hr : m*r=270*x) (hs : m*s=10*y) (ht : m*t=54*z)
    (hn : 135*x^2+5*y^2+27*z^2=m*(p:ℤ))
    (htrace : r*x+s*y+t*z=2*(p:ℤ)) (hpar : (r+s+t)%2=0)
    (hx : ¬ (p:ℤ) ∣ x) (hpr : ¬ (p:ℤ) ∣ r)
    (hps : ¬ (p:ℤ) ∣ s) (hpt : ¬ (p:ℤ) ∣ t) :
    ∃ u v w : ℤ, 135*u^2+5*v^2+27*w^2=135*a^2+5*b^2+27*c^2 ∧
      u%2=1 ∧ v%2=1 ∧ w%2=1 ∧
      u.natAbs.gcd (v.natAbs.gcd w.natAbs) < a.natAbs.gcd (b.natAbs.gcd c.natAbs) := by
  let g := a.natAbs.gcd (b.natAbs.gcd c.natAbs)
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hgc : g ∣ c.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgpos : 0 < g := by
    by_contra! h
    have hzero : g = 0 := by omega
    rw [hzero] at hga
    have : a = 0 := by simpa using hga
    omega
  obtain ⟨α, hα⟩ : (g : ℤ) ∣ a := Int.natCast_dvd.mpr hga
  obtain ⟨β, hβ⟩ : (g : ℤ) ∣ b := Int.natCast_dvd.mpr hgb
  obtain ⟨γ, hγ⟩ : (g : ℤ) ∣ c := Int.natCast_dvd.mpr hgc
  have hprim : α.natAbs.gcd (β.natAbs.gcd γ.natAbs) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [mul_one, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
    change (g*α.natAbs).gcd ((g*β.natAbs).gcd (g*γ.natAbs)) =
      a.natAbs.gcd (b.natAbs.gcd c.natAbs)
    rw [hα,hβ,hγ]
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
  obtain ⟨f, hf⟩ : p ∣ g := hdiv
  have hfpos : 0 < f := by
    by_contra! h
    have hf0 : f = 0 := by omega
    simp [hf0] at hf
    omega
  have hfg : (g : ℤ) = (p : ℤ) * (f : ℤ) := by exact_mod_cast hf
  have hαpar : (g : ℤ)%2=1 ∧ α%2=1 := factors_odd (hα ▸ ha)
  have hβpar : β%2=1 := (factors_odd (hβ ▸ hb)).2
  have hγpar : γ%2=1 := (factors_odd (hγ ▸ hc)).2
  obtain ⟨hppar, hfpar⟩ := factors_odd (hfg ▸ hαpar.1)
  obtain ⟨i,j,k,hi,hj,hk,hL⟩ := choose_signs hp hp₂ hprim hpr hps hpt
  let A := i*α
  let B := j*β
  let C := k*γ
  let L := r*A+s*B+t*C
  change ¬ (p : ℤ) ∣ L at hL
  let U := (p:ℤ)*A-x*L
  let V := (p:ℤ)*B-y*L
  let W := (p:ℤ)*C-z*L
  have sign_odd {ε : ℤ} (h : ε = -1 ∨ ε = 1) : ε%2=1 := by
    rcases h with rfl | rfl <;> decide
  have sign_abs {ε X : ℤ} (h : ε = -1 ∨ ε = 1) : (ε*X).natAbs = X.natAbs := by
    rcases h with rfl | rfl <;> simp
  have sign_sq {ε X : ℤ} (h : ε = -1 ∨ ε = 1) : (ε*X)^2 = X^2 := by
    rcases h with rfl | rfl <;> ring
  have hA : A%2=1 := product_odd (sign_odd hi) hαpar.2
  have hB : B%2=1 := product_odd (sign_odd hj) hβpar
  have hC : C%2=1 := product_odd (sign_odd hk) hγpar
  have hLmod : L%2=0 := by
    obtain ⟨A', hA'⟩ : ∃ q : ℤ, A=2*q+1 := ⟨A/2, by omega⟩
    obtain ⟨B', hB'⟩ : ∃ q : ℤ, B=2*q+1 := ⟨B/2, by omega⟩
    obtain ⟨C', hC'⟩ : ∃ q : ℤ, C=2*q+1 := ⟨C/2, by omega⟩
    have hdivL : (2 : ℤ) ∣ L := by
      refine ⟨r*A'+s*B'+t*C'+(r+s+t)/2, ?_⟩
      have hsum : r+s+t=2*((r+s+t)/2) := by omega
      dsimp [L]
      rw [hA',hB',hC']
      linear_combination hsum
    omega
  have odd_reflect {q T : ℤ} (hT : T%2=1) : ((p:ℤ)*T-q*L)%2=1 := by
    rw [Int.sub_emod, Int.mul_emod (p:ℤ) T, Int.mul_emod q L,
      hppar, hT, hLmod] <;> simp
  have hUpar : U%2=1 := odd_reflect hA
  have hVpar : V%2=1 := odd_reflect hB
  have hWpar : W%2=1 := odd_reflect hC
  have hUnit : ¬ (p:ℤ) ∣ U := by
    intro h
    have hprod : (p:ℤ) ∣ x*L := by
      rw [show x*L = (p:ℤ)*A-U by dsimp [U]; ring]
      exact dvd_sub (dvd_mul_right _ _) h
    exact hL ((prime_cast_dvd_mul hp hprod).resolve_left hx)
  have hLinear : r*U+s*V+t*W=-(p:ℤ)*L := by
    dsimp [U,V,W,L]
    linear_combination -(r*A+s*B+t*C)*htrace
  have hinv (X T q : ℤ) (h : X=(p:ℤ)*T-q*L) :
      (p:ℤ)*X-q*(r*U+s*V+t*W)=(p:ℤ)^2*T := by rw [hLinear,h]; ring
  let d := U.natAbs.gcd (V.natAbs.gcd W.natAbs)
  have hdu : (d:ℤ) ∣ U := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdv : (d:ℤ) ∣ V := Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hdw : (d:ℤ) ∣ W := Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hdL : (d:ℤ) ∣ r*U+s*V+t*W :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right hdu r) (dvd_mul_of_dvd_right hdv s))
      (dvd_mul_of_dvd_right hdw t)
  have hdPart {X T q : ℤ} (h : X=(p:ℤ)*T-q*L) (hdX : (d:ℤ) ∣ X) :
      d ∣ p^2*T.natAbs := by
    have hh : (d:ℤ) ∣ (p:ℤ)^2*T := by
      rw [← hinv X T q h]
      exact dvd_sub (dvd_mul_of_dvd_right hdX _) (dvd_mul_of_dvd_right hdL _)
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using Int.natCast_dvd.mp hh
  have hgprim : A.natAbs.gcd (B.natAbs.gcd C.natAbs)=1 := by
    dsimp [A,B,C]
    rw [sign_abs hi, sign_abs hj, sign_abs hk, hprim]
  have hpow : d ∣ p^2 := by
    have hh := Nat.dvd_gcd (hdPart (X:=U) (T:=A) (q:=x) rfl hdu)
      (Nat.dvd_gcd (hdPart (X:=V) (T:=B) (q:=y) rfl hdv)
        (hdPart (X:=W) (T:=C) (q:=z) rfl hdw))
    rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, hgprim, mul_one] at hh
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hpow
  have he0 : e=0 := by
    by_contra h
    have hh : p ∣ d := by rw [he]; exact dvd_pow_self p h
    exact hUnit (Int.natCast_dvd.mpr (hh.trans (Nat.gcd_dvd_left _ _)))
  have hd1 : d=1 := by simpa [he0] using he
  have hCross : m*L=270*A*x+10*B*y+54*C*z := by
    dsimp [L]
    linear_combination A*hr+B*hs+C*ht
  have hscaled :
      m*(135*U^2+5*V^2+27*W^2-(p:ℤ)^2*(135*A^2+5*B^2+27*C^2))=0 := by
    dsimp [U,V,W]
    linear_combination (m*(p:ℤ)*L)*hCross+(m*L^2)*hn
  have hQ : 135*U^2+5*V^2+27*W^2=(p:ℤ)^2*(135*A^2+5*B^2+27*C^2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hm)
  have hQsign : 135*A^2+5*B^2+27*C^2=135*α^2+5*β^2+27*γ^2 := by
    dsimp [A,B,C]
    rw [sign_sq hi, sign_sq hj, sign_sq hk]
  refine ⟨(f:ℤ)*U,(f:ℤ)*V,(f:ℤ)*W,?_,
    product_odd hfpar hUpar,product_odd hfpar hVpar,product_odd hfpar hWpar,?_⟩
  · rw [hα,hβ,hγ,hfg]
    linear_combination (f:ℤ)^2*hQ + ((f:ℤ)^2*(p:ℤ)^2)*hQsign
  · simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    change f*d < g
    rw [hd1,mul_one,hf]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1<p by omega) hfpos

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private theorem certified_reflection (p : ℕ)
    (hp : p ∈ ([41, 61, 73, 83, 89, 97, 101, 113, 131, 137, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
     211, 223, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 331,
     337, 349, 353, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
     461, 463, 467, 479, 487, 491, 499, 503] : List ℕ)) :
    ∃ m x y z r s t : ℤ,
      p.Prime ∧ 2<p ∧ m≠0 ∧ m*r=270*x ∧ m*s=10*y ∧ m*t=54*z ∧
      135*x^2+5*y^2+27*z^2=m*(p:ℤ) ∧ r*x+s*y+t*z=2*(p:ℤ) ∧ (r+s+t)%2=0 ∧
      (¬ (p:ℤ) ∣ x) ∧ (¬ (p:ℤ) ∣ r) ∧ (¬ (p:ℤ) ∣ s) ∧ (¬ (p:ℤ) ∣ t) := by
  let entries : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [
    (41, 135, 3, 27, 5, 6, 2, 2),
    (61, 270, 3, 54, 5, 3, 2, 1),
    (73, 135, 1, 27, 15, 2, 2, 6),
    (83, 10, 1, 2, 5, 27, 2, 27),
    (89, 10, 1, 4, 5, 27, 4, 27),
    (97, 135, 5, 27, 15, 10, 2, 6),
    (101, 270, 7, 54, 15, 7, 2, 3),
    (113, 10, 1, 8, 5, 27, 8, 27),
    (131, 10, 1, 10, 5, 27, 10, 27),
    (137, 135, 3, 54, 10, 6, 4, 4),
    (149, 27, 1, 27, 3, 10, 10, 6),
    (157, 135, 2, 54, 15, 4, 4, 6),
    (163, 5, 1, 1, 5, 54, 2, 54),
    (167, 1, 1, 1, 1, 270, 10, 54),
    (179, 10, 1, 14, 5, 27, 14, 27),
    (181, 27, 3, 27, 1, 30, 10, 2),
    (191, 10, 3, 2, 5, 81, 2, 27),
    (193, 135, 11, 27, 15, 22, 2, 6),
    (197, 10, 3, 4, 5, 81, 4, 27),
    (199, 2, 1, 2, 3, 135, 10, 81),
    (211, 5, 1, 7, 5, 54, 14, 54),
    (223, 135, 4, 27, 30, 8, 2, 12),
    (229, 2, 1, 4, 3, 135, 20, 81),
    (233, 135, 9, 27, 25, 18, 2, 10),
    (239, 10, 3, 10, 5, 81, 10, 27),
    (241, 2, 1, 8, 1, 135, 40, 27),
    (251, 27, 4, 27, 6, 40, 10, 12),
    (257, 135, 3, 81, 5, 6, 6, 2),
    (263, 1, 1, 2, 2, 270, 20, 108),
    (269, 27, 5, 27, 3, 50, 10, 6),
    (271, 135, 8, 27, 30, 16, 2, 12),
    (277, 54, 1, 54, 3, 5, 10, 3),
    (281, 10, 1, 20, 5, 27, 20, 27),
    (283, 5, 1, 11, 5, 54, 22, 54),
    (293, 54, 3, 54, 1, 15, 10, 1),
    (307, 5, 2, 8, 5, 108, 16, 54),
    (313, 54, 1, 54, 9, 5, 10, 9),
    (317, 10, 3, 16, 5, 81, 16, 27),
    (331, 2, 1, 10, 1, 135, 50, 27),
    (337, 54, 5, 54, 3, 25, 10, 3),
    (349, 2, 1, 8, 3, 135, 40, 81),
    (353, 54, 3, 54, 11, 15, 10, 11),
    (359, 27, 4, 27, 12, 40, 10, 24),
    (373, 54, 5, 54, 9, 25, 10, 9),
    (379, 5, 3, 1, 5, 162, 2, 54),
    (383, 1, 1, 1, 3, 270, 10, 162),
    (389, 10, 3, 20, 5, 81, 20, 27),
    (397, 54, 7, 54, 3, 35, 10, 3),
    (401, 270, 17, 54, 45, 17, 2, 9),
    (409, 135, 11, 54, 30, 22, 4, 12),
    (419, 10, 1, 26, 5, 27, 26, 27),
    (421, 270, 27, 54, 5, 27, 2, 1),
    (431, 10, 3, 22, 5, 81, 22, 27),
    (433, 54, 7, 54, 9, 35, 10, 9),
    (439, 2, 1, 10, 3, 135, 50, 81),
    (443, 270, 7, 108, 45, 7, 4, 9),
    (449, 135, 9, 81, 25, 18, 6, 10),
    (457, 135, 5, 27, 45, 10, 2, 18),
    (461, 27, 7, 27, 9, 70, 10, 18),
    (463, 135, 16, 27, 30, 32, 2, 12),
    (467, 135, 12, 81, 20, 24, 6, 8),
    (479, 27, 2, 27, 18, 20, 10, 36),
    (487, 135, 8, 81, 30, 16, 6, 12),
    (491, 27, 8, 27, 6, 80, 10, 12),
    (499, 5, 2, 16, 5, 108, 32, 54),
    (503, 1, 1, 5, 3, 270, 50, 162)]
  let valid : (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) → Prop := fun entry =>
    let q := entry.1
    let m := entry.2.1
    let x := entry.2.2.1
    let y := entry.2.2.2.1
    let z := entry.2.2.2.2.1
    let r := entry.2.2.2.2.2.1
    let s := entry.2.2.2.2.2.2.1
    let t := entry.2.2.2.2.2.2.2
    q.Prime ∧ 2<q ∧ m≠0 ∧ m*r=270*x ∧ m*s=10*y ∧ m*t=54*z ∧
      135*x^2+5*y^2+27*z^2=m*(q:ℤ) ∧ r*x+s*y+t*z=2*(q:ℤ) ∧ (r+s+t)%2=0 ∧
      (¬ (q:ℤ) ∣ x) ∧ (¬ (q:ℤ) ∣ r) ∧ (¬ (q:ℤ) ∣ s) ∧ (¬ (q:ℤ) ∣ t)
  have hall : entries.all (fun e => decide (valid e)) = true := by decide
  have hlist : entries.map Prod.fst = [41, 61, 73, 83, 89, 97, 101, 113, 131, 137, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
     211, 223, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 331,
     337, 349, 353, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
     461, 463, 467, 479, 487, 491, 499, 503] := rfl
  rw [← hlist] at hp
  obtain ⟨entry, hmem, hprime⟩ := List.mem_map.mp hp
  rcases entry with ⟨q,m,x,y,z,r,s,t⟩
  change q=p at hprime
  subst q
  exact ⟨m,x,y,z,r,s,t,
    of_decide_eq_true ((List.all_eq_true.mp hall) (p,m,x,y,z,r,s,t) hmem)⟩

/-- A small prime divides the gcd, and none of the certified primes does. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c : ℤ),
    n ∉ ([0,1,2,6,7,9,11,16,20,84,85,86,111,294] : List ℕ) →
    135*a^2+5*b^2+27*c^2=120*(n:ℤ)+23 → a%2=1 → b%2=1 → c%2=1 →
    let g := a.natAbs.gcd (b.natAbs.gcd c.natAbs)
    1<g → (¬ 5∣g) → (¬ 7∣g) →
    (∃ p : ℕ, p.Prime ∧ p≤503 ∧ p∣g) →
    (∀ p ∈ ([41, 61, 73, 83, 89, 97, 101, 113, 131, 137, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 331,
      337, 349, 353, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
      461, 463, 467, 479, 487, 491, 499, 503] : List ℕ), ¬ p∣g) →
    ∃ u v w : ℤ, 135*u^2+5*v^2+27*w^2=120*(n:ℤ)+23 ∧
      u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ u.natAbs.gcd (v.natAbs.gcd w.natAbs)<g

/-- Every prime divisor of the gcd is above the certified search range. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b c : ℤ),
    n ∉ ([0,1,2,6,7,9,11,16,20,84,85,86,111,294] : List ℕ) →
    135*a^2+5*b^2+27*c^2=120*(n:ℤ)+23 → a%2=1 → b%2=1 → c%2=1 →
    let g := a.natAbs.gcd (b.natAbs.gcd c.natAbs)
    1<g → (¬ 5∣g) → (¬ 7∣g) →
    (∀ p : ℕ, p.Prime → p∣g → 503<p) →
    ∃ u v w : ℤ, 135*u^2+5*v^2+27*w^2=120*(n:ℤ)+23 ∧
      u%2=1 ∧ v%2=1 ∧ w%2=1 ∧ u.natAbs.gcd (v.natAbs.gcd w.natAbs)<g

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h₁ h₂ n a b c hn hQ ha hb hc hg h5 h7
  by_cases hcert : ∃ p ∈ ([41, 61, 73, 83, 89, 97, 101, 113, 131, 137, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
       211, 223, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 331,
       337, 349, 353, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
       461, 463, 467, 479, 487, 491, 499, 503] : List ℕ),
      p ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs)
  · obtain ⟨p,hp,hd⟩ := hcert
    obtain ⟨m,x,y,z,r,s,t,hprime,hp₂,hm,hr,hs,ht,hN,htrace,hpar,hx,hpr,hps,hpt⟩ :=
      certified_reflection p hp
    obtain ⟨u,v,w,hform,hu,hv,hw,hgcd⟩ :=
      reflection_descends hprime hp₂ ha hb hc hd hm hr hs ht hN htrace hpar hx hpr hps hpt
    exact ⟨u,v,w,hform.trans hQ,hu,hv,hw,hgcd⟩
  · by_cases hsmall : ∃ p : ℕ, p.Prime ∧ p≤503 ∧ p ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs)
    · exact h₁ n a b c hn hQ ha hb hc hg h5 h7 hsmall (fun p hp hd => hcert ⟨p,hp,hd⟩)
    · exact h₂ n a b c hn hQ ha hb hc hg h5 h7
        (fun p hp hd => lt_of_not_ge (fun h => hsmall ⟨p,hp,h,hd⟩))

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
