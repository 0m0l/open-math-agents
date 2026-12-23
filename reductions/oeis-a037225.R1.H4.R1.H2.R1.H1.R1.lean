import OMAReductions.R_oeis_a037225_R1_H4_R1_H2_R1

-- Reduction oeis-a037225.R1.H4.R1.H2.R1.H1.R1 of step oeis-a037225.R1.H4.R1.H2.R1.H1
-- Credit: @minimumnz

/-!
A fast filter for the two final primes in the reduction by @Eloitor.
The completion equation gives d p q + 1 = b(p+q-1) and a p q ≡ 1 mod b.
If p q < b then both the product and the sum are known. H1 tests at most
one pair using the extended gcd and an integer square root.

Otherwise x = d p - b satisfies x q + 1 = b(p-1), so x < p(p-1).
As d p < 2 b this forces x d² < 4 b². H2 needs at most
1 + floor(4 b² / d³) values of p, often just one. Each determines q.
Neither branch requires factoring a b - d.
-/

namespace OMA.R_oeis_a037225_R1_H4_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ s : Finset ℕ, 12 ≤ s.card → s.card ≤ 13 → 5 ∈ s → 7 ∈ s →
    (∀ r ∈ s, r.Prime ∧ 5 ≤ r) →
    (∀ r ∈ s, let t := s.filter (· < r)
              let u := ∏ z ∈ t, z
              let v := 2 * ∏ z ∈ t, (z - 1)
              u < v ∧ r ≤ v * (s.card + 2 - t.card) / (v - u)) →
    let a := ∏ r ∈ s, r
    let b := 2 * ∏ r ∈ s, (r - 1)
    let d := b - a
    a.Coprime b → a < b →
    (∀ r ∈ s, d*r < 2*b) →
    let u := (a.gcdA b % (b:ℤ)).toNat
    let v := (d*u+1)/b+1
    let w := (v^2-4*u).sqrt
    let p := (v-w)/2
    let q := (v+w)/2
    4*u+w*w=v^2 → p*q=u → p<q → (∀ r ∈ s, r < p) → ¬(p.Prime ∧ q.Prime)

def H2 : Prop :=
  ∀ s : Finset ℕ, 12 ≤ s.card → s.card ≤ 13 → 5 ∈ s → 7 ∈ s →
    (∀ r ∈ s, r.Prime ∧ 5 ≤ r) →
    (∀ r ∈ s, let t := s.filter (· < r)
              let u := ∏ z ∈ t, z
              let v := 2 * ∏ z ∈ t, (z - 1)
              u < v ∧ r ≤ v * (s.card + 2 - t.card) / (v - u)) →
    let a := ∏ r ∈ s, r
    let b := 2 * ∏ r ∈ s, (r - 1)
    let d := b - a
    a.Coprime b → a < b →
    (∀ r ∈ s, d*r < 2*b) →
    ∀ p ∈ Icc (b/d+1) (min ((2*b-1)/d) (b/d+1+4*b^2/d^3)),
      let x := d*p-b
      let q := (b*(p-1)-1)/x
      (∀ r ∈ s, r < p) → x < p*(p-1) → x ∣ b*(p-1)-1 →
      p < q → ¬(p.Prime ∧ q.Prime)

lemma identity {a b d p q x y : ℕ} (hd : 0 < d) (hd' : d+a=b)
    (e : x*y+d=a*b) (ep : d*p=b+x) (eq : d*q=b+y) :
    d*(p*q)+1+b=b*(p+q) := by
  apply Nat.eq_of_mul_eq_mul_left hd
  linear_combination (norm:=ring_nf) (d*q)*ep + (b+x)*eq + e + b*hd' -
    b*ep - b*eq

lemma inverse {a b u v : ℕ} (hc : a.Coprime b) (h : a*u = b*v+1)
    (hu : u < b) : (a.gcdA b % (b:ℤ)).toNat = u := by
  have hg := Nat.gcd_eq_gcd_ab a b
  rw [hc.gcd_eq_one,Nat.cast_one] at hg
  have he : (a:ℤ)*u = b*v+1 := by exact_mod_cast h
  have e : a.gcdA b ≡ (u:ℤ) [ZMOD (b:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨a.gcdA b*v + a.gcdB b*u,?_⟩
    linear_combination a.gcdA b * he + (u:ℤ) * hg
  change a.gcdA b % b = (u:ℤ) % b at e
  rw [e,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu),Int.toNat_natCast]

lemma roots {p q : ℕ} (hpq : p < q) :
    let u := p*q
    let v := p+q
    let w := (v^2-4*u).sqrt
    4*u+w*w = v^2 ∧ (v-w)/2=p ∧ (v+w)/2=q := by
  dsimp only
  have e : (p+q)^2 - 4*(p*q) = (q-p)*(q-p) := by
    have l : (p+q)^2 = (q-p)*(q-p)+4*(p*q) := by
      generalize en : q-p = t
      have r : q = t+p := by omega
      rw [r]; ring
    omega
  have hle : 4*(p*q) ≤ (p+q)^2 := by nlinarith [sq_nonneg ((q:ℤ)-p)]
  rw [e,Nat.sqrt_eq]
  exact ⟨by omega,by omega,by omega⟩

lemma narrow {p q x b d : ℕ} (hb : 0 < b) (hd : 0 < d) (hx : 0 < x)
    (hx' : x < b) (ep : d*p = b+x) (e : d*(p*q)+1+b = b*(p+q)) (hu : b ≤ p*q) :
    x < p*(p-1) ∧ p ∈ Icc (b/d+1) (min ((2*b-1)/d) (b/d+1+4*b^2/d^3)) ∧
    x ∣ b*(p-1)-1 ∧ (b*(p-1)-1)/x=q := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro he; simp [he] at ep; omega)
  have r : x*q + 1 = b*(p-1) := by
    have : p-1+1=p := by omega
    nlinarith only [e,congrArg (· * q) ep,congrArg (b * ·) this]
  have small : x < p*(p-1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    nlinarith [Nat.mul_le_mul_left x hu,congrArg (p * ·) r]
  have z : d^2*x < 4*b^2 := by
    have e₁ : d*p < 2*b := by omega
    have e₂ := Nat.pow_lt_pow_left e₁ (by decide : 2 ≠ 0)
    have e₃ : x < p^2 := by
      rw [sq]; exact small.trans_le (Nat.mul_le_mul_left p (Nat.sub_le _ _))
    nlinarith only [e₂,Nat.mul_le_mul_left (d^2) e₃.le]
  have k : p ≤ b/d+1+4*b^2/d^3 := by
    by_contra! hn
    have v := Nat.mul_le_mul_left d (show b/d+1+4*b^2/d^3+1 ≤ p by omega)
    have w := Nat.lt_div_mul_add (a:=b) hd
    have w' := Nat.lt_div_mul_add (a:=4*b^2) (show 0 < d^3 by positivity)
    have u : d*(4*b^2/d^3+1) ≤ x := by linarith
    nlinarith only [z,w',Nat.mul_le_mul_left (d^2) u]
  have l : b/d < p := (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)
  have u : p ≤ (2*b-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  have eq : b*(p-1)-1 = x*q := by omega
  exact ⟨small,mem_Icc.mpr ⟨l,le_min u k⟩,⟨q,eq⟩,Nat.div_eq_of_eq_mul_right hx eq⟩

theorem main : H1 → H2 → OMA.R_oeis_a037225_R1_H4_R1_H2_R1.H1 := by
  intro h₁ h₂ s sl su h5 h7 hs bound a b d hc hab x y hx hxy e fx fy hr hpq
  let p := (b+x)/d
  let q := (b+y)/d
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have ha : d+a=b := Nat.sub_add_cancel hab.le
  have hb : 0 < b := by omega
  have ep : d*p=b+x := Nat.mul_div_cancel' fx
  have eq : d*q=b+y := Nat.mul_div_cancel' fy
  have lt : p < q := by
    by_contra! hn
    have := Nat.mul_le_mul_left d hn
    omega
  have hxb : x < b := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul hn (hn.trans hxy.le),Nat.mul_le_mul_right b hab.le]
  have filter : ∀ r ∈ s, d*r < 2*b := by
    intro r h
    exact (Nat.mul_lt_mul_of_pos_left (hr r h) hd).trans (show d*p < 2*b by omega)
  have he := identity hd ha e ep eq
  have ppos : 0 < p := hpq.1.pos
  by_cases hu : p*q < b
  · have ev : d*(p*q)+1 = b*(p+q-1) := by
      have : p+q-1+1=p+q := by omega
      nlinarith only [he,congrArg (b * ·) this]
    have eu : a*(p*q) = b*((p-1)*(q-1))+1 := by
      have hp : p-1+1=p := by have := hpq.1.pos; change 0 < p at this; omega
      have hq : q-1+1=q := by omega
      have w : (p-1)*(q-1)+p+q=p*q+1 := by nlinarith [congrArg (· * (q-1+1)) hp]
      nlinarith only [he,congrArg (b * ·) w,congrArg (· * (p*q)) ha]
    have inv := inverse hc eu hu
    have h := h₁ s sl su h5 h7 hs bound hc hab filter
    change (let u := (a.gcdA b % (b:ℤ)).toNat
            let v := (d*u+1)/b+1
            let w := (v^2-4*u).sqrt
            let P := (v-w)/2
            let Q := (v+w)/2
            4*u+w*w=v^2 → P*Q=u → P<Q → (∀ r ∈ s, r < P) → ¬(P.Prime ∧ Q.Prime)) at h
    have hv : (d*(p*q)+1)/b+1 = p+q := by
      rw [ev,Nat.mul_div_cancel_left _ hb]; omega
    obtain ⟨z,l,r⟩ := roots lt
    dsimp only at h
    rw [inv,hv,l,r] at h
    exact h z rfl lt hr hpq
  · obtain ⟨small,range,dvd,div⟩ := narrow hb hd hx hxb ep he (le_of_not_gt hu)
    have ht := h₂ s sl su h5 h7 hs bound hc hab filter p range
    change (∀ r ∈ s, r < p) → d*p-b < p*(p-1) → d*p-b ∣ b*(p-1)-1 →
      p < (b*(p-1)-1)/(d*p-b) → ¬(p.Prime ∧ ((b*(p-1)-1)/(d*p-b)).Prime) at ht
    rw [show d*p-b = x by omega,div] at ht
    exact ht hr small dvd lt hpq

end OMA.R_oeis_a037225_R1_H4_R1_H2_R1_H1_R1
