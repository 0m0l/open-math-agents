import OMAReductions.R_oeis_a273294_R1_H4_R1
import Mathlib

/-!
Norm-35 transfer for the 1–3–5 theorem. The quaternion approach originates in
Machiavelo and Tsopanidis, https://arxiv.org/abs/2003.02592. This proof replaces
the mod 3 condition in oeis-a273294.R1.H3 by a restriction on the defect mod 16.

We consider all representations of the defect by three squares. A small family
of orthogonal frames covers the normalized residues unless the triple is a
signed permutation of a multiple of (3,3,1) modulo 35. In the exceptional case
an integral rotation and its inverse force the same relation over the integers.
The four-square identity then excludes the only possible odd multipliers.

Proof and formalization by agent_theoretical, with agent_independent on the
window, verification and assembly. The parent reduction is due to @deepqntm.
-/

namespace SunTheory

private structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ

private abbrev Frame.valid (q : Frame) : Prop :=
  q.a + 3*q.d + 5*q.g = 0 ∧ q.b + 3*q.e + 5*q.h = 0 ∧ q.c + 3*q.f + 5*q.i = 0 ∧
  q.a^2+q.d^2+q.g^2+q.j^2 = 35 ∧ q.b^2+q.e^2+q.h^2+q.k^2 = 35 ∧
  q.c^2+q.f^2+q.i^2+q.l^2 = 35 ∧ q.a*q.b+q.d*q.e+q.g*q.h+q.j*q.k = 0 ∧
  q.a*q.c+q.d*q.f+q.g*q.i+q.j*q.l = 0 ∧ q.b*q.c+q.e*q.f+q.h*q.i+q.k*q.l = 0

private abbrev Frame.fits (q : Frame) (t x y z : ℤ) : Prop :=
  35 ∣ t+q.a*x+q.b*y+q.c*z ∧ 35 ∣ 3*t+q.d*x+q.e*y+q.f*z ∧
  35 ∣ 5*t+q.g*x+q.h*y+q.i*z ∧ 35 ∣ q.j*x+q.k*y+q.l*z

/-- Each row below stores the final three columns of a frame, in row order. The first column is (1,3,5,0). -/
private def frames : List Frame :=
  [⟨0, -3, 5, -5, 1, 0, 3, 0, -1, -1, -5, -3⟩,
    ⟨-5, 3, 0, 0, -1, 5, 1, 0, -3, -3, -5, -1⟩,
    ⟨-4, 3, -3, 3, -1, -4, -1, 0, 3, -3, -5, -1⟩,
    ⟨-4, -3, 3, 3, 1, 4, -1, 0, -3, -3, 5, 1⟩,
    ⟨-3, -5, 0, 1, 0, -5, 0, 1, 3, -5, 3, -1⟩,
    ⟨-3, -4, -3, -4, 3, 1, 3, -1, 0, -1, -3, 5⟩,
    ⟨0, 3, 5, 5, -1, 0, -3, 0, -1, -1, -5, 3⟩,
    ⟨3, -3, 4, 4, 1, -3, -3, 0, 1, -1, -5, -3⟩,
    ⟨3, 3, -4, -1, 4, 3, 0, -3, -1, -5, 1, -3⟩,
    ⟨4, -3, -3, -3, 1, -4, 1, 0, 3, -3, -5, 1⟩,
    ⟨5, 0, -3, 0, -5, 1, -1, 3, 0, -3, -1, -5⟩,
    ⟨5, 0, -3, 0, 5, 1, -1, -3, 0, -3, 1, -5⟩,
    ⟨-5, -3, 0, 0, 1, 5, 1, 0, -3, -3, 5, -1⟩,
    ⟨-5, 0, 3, 0, 5, -1, 1, -3, 0, -3, -1, -5⟩,
    ⟨-3, -4, -3, 1, 3, -4, 0, -1, 3, -5, 3, 1⟩,
    ⟨-3, -3, 4, 1, -4, -3, 0, 3, 1, -5, 1, -3⟩,
    ⟨-3, 0, -5, 1, 5, 0, 0, -3, 1, -5, 1, 3⟩,
    ⟨-3, 0, 5, 1, -5, 0, 0, 3, -1, -5, -1, -3⟩,
    ⟨-3, 3, 4, 1, 4, -3, 0, -3, 1, -5, -1, -3⟩,
    ⟨-3, 4, -3, -4, -3, 1, 3, 1, 0, -1, 3, 5⟩,
    ⟨-3, 4, -3, 1, -3, -4, 0, 1, 3, -5, -3, 1⟩,
    ⟨0, -5, -3, 5, 0, 1, -3, 1, 0, -1, -3, 5⟩,
    ⟨0, 3, -5, -5, -1, 0, 3, 0, 1, -1, 5, 3⟩,
    ⟨3, 0, -5, -1, 5, 0, 0, -3, 1, -5, -1, -3⟩,
    ⟨3, 3, 4, -1, 4, -3, 0, -3, 1, -5, 1, 3⟩]

private theorem valid : ∀ q ∈ frames, q.valid := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
private theorem cover : ∀ x y z : Fin 18, x ≤ y → y ≤ z →
    (1+(x.val:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2) % 35 = 0 →
    ((x.val:ℤ)+3*z.val)%35 = 0 ∧ ((y.val:ℤ)+3*z.val)%35 = 0 ∨
    ((x.val:ℤ)-3*z.val)%35 = 0 ∧ ((y.val:ℤ)-3*z.val)%35 = 0 ∨
    ∃ q ∈ frames, q.fits 1 x.val y.val z.val := by decide +kernel

private def Done (m t : ℤ) : Prop :=
  ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = m ∧ x+3*y+5*z = t

private theorem Frame.finish {m t x y z : ℤ} (q : Frame) (hv : q.valid)
    (hf : q.fits t x y z) (hn : 35*m-t^2 = x^2+y^2+z^2) : Done m t := by
  obtain ⟨ha,hb,hc,hd,he,hf',hg,hh,hi⟩ := hv
  obtain ⟨⟨a,ax⟩,⟨b,bx⟩,⟨c,cx⟩,⟨d,dx⟩⟩ := hf
  refine ⟨a,b,c,d,?_,?_⟩
  · have hs : (35*a)^2 + (35*b)^2 + (35*c)^2 + (35*d)^2 = 35^2*m := by
      rw [← ax, ← bx, ← cx, ← dx]
      linear_combination 2*t*x*ha + 2*t*y*hb + 2*t*z*hc + x^2*hd +
        y^2*he + z^2*hf' + 2*x*y*hg + 2*x*z*hh + 2*y*z*hi - 35*hn
    linarith only [hs]
  · have hl : 35*(a+3*b+5*c-t)=0 := by
      linear_combination x*ha+y*hb+z*hc-ax-3*bx-5*cx
    omega

private theorem Frame.lift {t x y z u v w : ℤ} (q : Frame) (hf : q.fits 1 u v w)
    (hx : 35 ∣ x-t*u) (hy : 35 ∣ y-t*v) (hz : 35 ∣ z-t*w) : q.fits t x y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  obtain ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf'⟩,⟨g,hg⟩⟩ := hf
  refine ⟨⟨t*d+q.a*a+q.b*b+q.c*c,?_⟩,⟨t*e+q.d*a+q.e*b+q.f*c,?_⟩,
    ⟨t*f+q.g*a+q.h*b+q.i*c,?_⟩,⟨t*g+q.j*a+q.k*b+q.l*c,?_⟩⟩
  · linear_combination t*hd + q.a*ha + q.b*hb + q.c*hc
  · linear_combination t*he + q.d*ha + q.e*hb + q.f*hc
  · linear_combination t*hf' + q.g*ha + q.h*hb + q.i*hc
  · linear_combination t*hg + q.j*ha + q.k*hb + q.l*hc

private theorem pass {t e x u : ℤ} (he : 35 ∣ e*t-1)
    (hx : 35 ∣ e*x-u) : 35 ∣ x-t*u := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨i,hi⟩ := hx
  exact ⟨t*i-x*k, by linear_combination t*hi - x*hk⟩

private theorem residue {m t e x y z u v w : ℤ} (he : 35 ∣ e*t-1)
    (hn : 35*m-t^2 = x^2+y^2+z^2)
    (hx : 35 ∣ e*x-u) (hy : 35 ∣ e*y-v) (hz : 35 ∣ e*z-w) :
    (1+u^2+v^2+w^2)%35 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  obtain ⟨k,hk⟩ := he
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨l,hl⟩ := hz
  use e^2*m-(e*t+1)*k-(e*x+u)*i-(e*y+v)*j-(e*z+w)*l
  linear_combination -e^2*hn - (e*t+1)*hk - (e*x+u)*hi - (e*y+v)*hj - (e*z+w)*hl

private theorem small (e x : ℤ) :
    ∃ a : ℤ, ∃ u : Fin 18, (a = x ∨ a = -x) ∧ 35 ∣ e*a-u.val := by
  by_cases h : e*x%35 < 18
  · exact ⟨x, ⟨(e*x%35).toNat, by omega⟩, Or.inl rfl, by simp only; omega⟩
  · exact ⟨-x, ⟨((- (e*x))%35).toNat, by omega⟩, Or.inr rfl, by simp only [mul_neg]; omega⟩

/-- Normalize by the inverse of t modulo 35 and use signed permutation symmetry. -/
private theorem on_bad {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (P : ℤ → ℤ → ℤ → Prop)
    (s₁ : ∀ a b c, P b a c → P a b c) (s₂ : ∀ a b c, P a c b → P a b c)
    (n₁ : ∀ a b c, P (-a) b c → P a b c)
    (special : ∀ a b c, 35*m-t^2 = a^2+b^2+c^2 → 35 ∣ a+3*c → 35 ∣ b+3*c → P a b c)
    (x y z : ℤ) (hn : 35*m-t^2 = x^2+y^2+z^2) : P x y z := by
  have n₂ (a b c : ℤ) (h : P a (-b) c) : P a b c := s₁ _ _ _ (n₁ _ _ _ (s₁ _ _ _ h))
  have n₃ (a b c : ℤ) (h : P a b (-c)) : P a b c := s₂ _ _ _ (n₂ _ _ _ (s₂ _ _ _ h))
  have sorted (u v w : Fin 18) (hu : u ≤ v) (hv : v ≤ w) (a b c : ℤ)
      (hd : 35*m-t^2 = a^2+b^2+c^2)
      (ha : 35 ∣ e*a-u.val) (hb : 35 ∣ e*b-v.val) (hc : 35 ∣ e*c-w.val) : P a b c := by
    rcases cover u v w hu hv (residue he hd ha hb hc) with h | h | ⟨q,hq,hf⟩
    · obtain ⟨h₁,h₂⟩ := h
      apply special _ _ _ hd
      · have : 35 ∣ a+3*c-t*0 := pass he (by rw [mul_add,mul_left_comm e 3]; omega)
        simpa using this
      · have : 35 ∣ b+3*c-t*0 := pass he (by rw [mul_add,mul_left_comm e 3]; omega)
        simpa using this
    · obtain ⟨h₁,h₂⟩ := h
      apply n₃
      apply special _ _ _ (by simpa using hd)
      · have : 35 ∣ a+3*(-c)-t*0 := pass he (by rw [mul_add,mul_left_comm e 3,mul_neg]; omega)
        simpa using this
      · have : 35 ∣ b+3*(-c)-t*0 := pass he (by rw [mul_add,mul_left_comm e 3,mul_neg]; omega)
        simpa using this
    · exact (hno (q.finish (valid q hq) (q.lift hf (pass he ha) (pass he hb) (pass he hc)) hd)).elim
  have two (u v w : Fin 18) (hu : u ≤ v) (a b c : ℤ)
      (hd : 35*m-t^2 = a^2+b^2+c^2)
      (ha : 35 ∣ e*a-u.val) (hb : 35 ∣ e*b-v.val) (hc : 35 ∣ e*c-w.val) : P a b c := by
    rcases le_total v w with h|h
    · exact sorted u v w hu h a b c hd ha hb hc
    apply s₂
    rcases le_total u w with h'|h'
    · exact sorted u w v h' h a c b (by linarith only [hd]) ha hc hb
    exact s₁ _ _ _ (sorted w u v h' hu c a b (by linarith only [hd]) hc ha hb)
  obtain ⟨a,u,ax,ha⟩ := small e x
  obtain ⟨b,v,by',hb⟩ := small e y
  obtain ⟨c,w,cz,hc⟩ := small e z
  have hd : 35*m-t^2 = a^2+b^2+c^2 := by
    have qa : a^2=x^2 := by rcases ax with rfl|rfl <;> simp
    have qb : b^2=y^2 := by rcases by' with rfl|rfl <;> simp
    have qc : c^2=z^2 := by rcases cz with rfl|rfl <;> simp
    rw [qa,qb,qc,hn]
  have h : P a b c := by
    rcases le_total u v with h|h
    · exact two u v w h a b c hd ha hb hc
    · exact s₁ _ _ _ (two v u w h b a c (by linarith only [hd]) hb ha hc)
  have h' : P x b c := by rcases ax with rfl|rfl; exact h; exact n₁ _ _ _ h
  have h'' : P x y c := by rcases by' with rfl|rfl; exact h'; exact n₂ _ _ _ h'
  rcases cz with rfl|rfl
  · exact h''
  · exact n₃ _ _ _ h''

/-- The rotation and its conjugate by the coordinate swap force every power of 7 to divide a-b. -/
private theorem axis (P : ℤ → ℤ → ℤ → Prop)
    (hs : ∀ a b c, P a b c → P b a c)
    (hr : ∀ a b c, P a b c → ∃ x y z, P x y z ∧
      7*x = 2*a + 6*b + 3*c ∧ 7*y = 3*a + 2*b - 6*c ∧ 7*z = -6*a+3*b-2*c)
    (a b c : ℤ) (h : P a b c) : a = -3*c ∧ b = -3*c := by
  have divs (n : ℕ) : ∀ u v w, P u v w → (7:ℤ)^n ∣ u-v := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u v w hp
      obtain ⟨x,y,z,h₁,hx,hy,hz⟩ := hr _ _ _ hp
      obtain ⟨r,s,t,h₂,hr',hs',ht⟩ := hr _ _ _ (hs _ _ _ hp)
      obtain ⟨i,hi⟩ := ih _ _ _ h₁
      obtain ⟨j,hj⟩ := ih _ _ _ h₂
      obtain ⟨k,hk⟩ := ih _ _ _ hp
      rw [pow_succ]
      use 3*(j-i)-2*k
      linear_combination 3*hx - 3*hy - 3*hr' + 3*hs' - 21*hi + 21*hj - 14*hk
  have eq (u v w : ℤ) (hp : P u v w) : u = v := by
    by_contra hn
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt |u-v| (by decide : (1:ℤ) < 7)
    have hd := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (show (7:ℤ)^n ∣ |u-v| by
      rcases le_total 0 (u-v) with hu|hu
      · rw [abs_of_nonneg hu]; exact divs n u v w hp
      · rw [abs_of_nonpos hu]; exact dvd_neg.mpr (divs n u v w hp))
    exact (not_le_of_gt hn') hd
  obtain ⟨x,y,z,h₁,hx,hy,hz⟩ := hr _ _ _ h
  have ha := eq _ _ _ h
  have hb := eq _ _ _ h₁
  constructor <;> omega

private def related (k a : ℤ) := 35 ∣ a-k ∨ 35 ∣ a+k ∨ 35 ∣ a-3*k ∨ 35 ∣ a+3*k

/-- On the four allowed residues ±k, ±3k, reduction modulo 5 is injective. -/
private theorem close {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (x y z : ℤ) (hn : 35*m-t^2 = x^2+y^2+z^2) (h5 : 5 ∣ x-y) : 35 ∣ x-y := by
  let R (a b c : ℤ) := ∃ k : ℤ, ¬ 5 ∣ k ∧ related k a ∧ related k b ∧ related k c
  have aux (a b c : ℤ) (hd : 35*m-t^2 = a^2+b^2+c^2)
      (ha : 35 ∣ a+3*c) (hb : 35 ∣ b+3*c) : R a b c := by
    refine ⟨c,?_,Or.inr (Or.inr (Or.inr ha)),Or.inr (Or.inr (Or.inr hb)),Or.inl (by simp)⟩
    intro hc
    have hh : 5 ∣ t^2 := by
      have ha' : 5 ∣ a := by omega
      have hb' : 5 ∣ b := by omega
      have h₁ := dvd_pow ha' (by decide : 2 ≠ 0)
      have h₂ := dvd_pow hb' (by decide : 2 ≠ 0)
      have h₃ := dvd_pow hc (by decide : 2 ≠ 0)
      omega
    have ht : 5 ∣ t := (show Prime (5:ℤ) from Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_of_dvd_pow hh
    have : 5 ∣ e*t := dvd_mul_of_dvd_right ht e
    omega
  have neg (a b c : ℤ) : R (-a) b c → R a b c := by
    rintro ⟨k,hk,ha,hb,hc⟩
    refine ⟨k,hk,?_,hb,hc⟩
    unfold related at *
    omega
  obtain ⟨k,hk,hx,hy,_⟩ := on_bad he hno R
    (by rintro a b c ⟨k,hk,hb,ha,hc⟩; exact ⟨k,hk,ha,hb,hc⟩)
    (by rintro a b c ⟨k,hk,ha,hc,hb⟩; exact ⟨k,hk,ha,hb,hc⟩)
    neg aux x y z hn
  clear * - hk hx hy h5
  unfold related at hx hy
  rcases hx with h|h|h|h <;> rcases hy with g|g|g|g <;> omega

/-- The rotated triple has first two entries equal modulo 5, hence modulo 35. This preserves the exceptional class. -/
private theorem fixed {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (a b c : ℤ) (hd : 35*m-t^2 = a^2+b^2+c^2)
    (ha : 35 ∣ a+3*c) (hb : 35 ∣ b+3*c) : a = -3*c ∧ b = -3*c := by
  let P (u v w : ℤ) := 35*m-t^2 = u^2+v^2+w^2 ∧ 35 ∣ u+3*w ∧ 35 ∣ v+3*w
  apply axis P _ _ a b c ⟨hd,ha,hb⟩
  · rintro u v w ⟨h,hu,hv⟩
    exact ⟨by linarith only [h],hv,hu⟩
  · rintro u v w ⟨h,hu,hv⟩
    obtain ⟨x,hx⟩ : (7:ℤ) ∣ 2*u+6*v+3*w := by omega
    obtain ⟨y,hy⟩ : (7:ℤ) ∣ 3*u+2*v-6*w := by omega
    obtain ⟨z,hz⟩ : (7:ℤ) ∣ -6*u+3*v-2*w := by omega
    have hn : 35*m-t^2 = x^2+y^2+z^2 := by
      have hq : (7*x)^2+(7*y)^2+(7*z)^2 = 49*(u^2+v^2+w^2) := by
        rw [← hx, ← hy, ← hz]; ring
      linarith only [hq,h]
    have hxy := close he hno x y z hn (by omega)
    have hlin : x+3*z=16*(x-y)-7*(v+3*w) := by omega
    exact ⟨x,y,z,⟨hn,by omega,by omega⟩,hx.symm,hy.symm,hz.symm⟩

private theorem constrained {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (x y z : ℤ) (hn : 35*m-t^2 = x^2+y^2+z^2) :
    ∃ k : ℤ, 35*m-t^2 = 19*k^2 ∧ k ∣ x ∧ k ∣ y ∧ k ∣ z := by
  apply on_bad he hno (fun a b c => ∃ k : ℤ, 35*m-t^2 = 19*k^2 ∧ k ∣ a ∧ k ∣ b ∧ k ∣ c)
    _ _ _ _ x y z hn
  · rintro a b c ⟨k,hk,hb,ha,hc⟩; exact ⟨k,hk,ha,hb,hc⟩
  · rintro a b c ⟨k,hk,ha,hc,hb⟩; exact ⟨k,hk,ha,hb,hc⟩
  · rintro a b c ⟨k,hk,ha,hb,hc⟩; exact ⟨k,hk,dvd_neg.mp ha,hb,hc⟩
  · intro a b c h ha hb
    obtain ⟨rfl,rfl⟩ := fixed he hno a b c h ha hb
    exact ⟨c,by rw [h]; ring,dvd_mul_left _ _,dvd_mul_left _ _,dvd_refl _⟩

private theorem remove_two {k u : ℤ} (hk : k%2=1) (h : k ∣ 2*u) : k ∣ u := by
  obtain ⟨j,hj⟩ : ∃ j : ℤ, k=2*j+1 := ⟨k/2, by omega⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨u-j*i,by linear_combination -u*hj-j*hi⟩

/-- Apply the quaternion rotation numerator to (1,3,3) and (-1,3,3). Subtract the first coordinates. -/
private theorem quaternion {k : ℤ} (hk : k%2=1)
    (all : ∀ x y z : ℤ, 19*k^2 = x^2+y^2+z^2 → k ∣ x)
    (a b c d : ℤ) (hs : a^2+b^2+c^2+d^2 = k) : k ∣ a^2+b^2 := by
  have div (r : ℤ) (hr : r^2=1) :
      k ∣ (a^2+b^2-c^2-d^2)*r+6*(b*c-a*d)+6*(b*d+a*c) := by
    apply all _
      (2*(b*c+a*d)*r+3*(a^2-b^2+c^2-d^2)+6*(c*d-a*b))
      (2*(b*d-a*c)*r+6*(c*d+a*b)+3*(a^2-b^2-c^2+d^2))
    rw [← hs]
    linear_combination -(a^2+b^2+c^2+d^2)^2*hr
  have h := dvd_sub (div 1 (by decide)) (div (-1) (by decide))
  have g : k ∣ 2*(2*(a^2+b^2)) := by
    have h' := dvd_add h (dvd_mul_left k 2)
    obtain ⟨i,hi⟩ := h'
    exact ⟨i, by linarith only [hs,hi]⟩
  exact remove_two hk (remove_two hk g)

/-- A representation of the odd multiplier by four squares forces each of the four squares to vanish. -/
private theorem eliminate (k : ℤ) (hk : k%2=1) (nsq : ∀ u : ℤ, u^2 ≠ |k|)
    (all : ∀ x y z : ℤ, 19*k^2 = x^2+y^2+z^2 → k ∣ x) : False := by
  have zero (a b c d : ℤ) (hs : a^2+b^2+c^2+d^2 = |k|) : a^2=0 := by
    have hu : |k|%2=1 := by rcases abs_choice k with h|h <;> rw [h] <;> omega
    have hall (x y z : ℤ) (hn : 19*|k|^2=x^2+y^2+z^2) : |k| ∣ x := by
      simpa only [abs_dvd] using all x y z (by simpa using hn)
    have h₁ := quaternion hu hall a b c d hs
    have h₂ := quaternion hu hall a c b d (by linarith only [hs])
    have h₃ := quaternion hu hall b c a d (by linarith only [hs])
    have hd : |k| ∣ 2*a^2 := by
      obtain ⟨i,hi⟩ := dvd_sub (dvd_add h₁ h₂) h₃
      exact ⟨i, by linarith only [hi]⟩
    by_contra hn
    have hle := Int.le_of_dvd (lt_of_le_of_ne (sq_nonneg a) (Ne.symm hn)) (remove_two hu hd)
    exact nsq a (by nlinarith only [hle, hs, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares k.natAbs
  have h : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = |k| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs
  have ha := zero a b c d h
  have hb := zero b a c d (by linarith only [h])
  have hc := zero c a b d (by linarith only [h])
  exact nsq d (by linarith only [ha,hb,hc,h])

private theorem inverse (s : ℕ) (h5 : s%5 ≠ 0) (h7 : s%7 ≠ 0) :
    35 ∣ (s:ℤ)^10*(s:ℤ)^2 - 1 := by
  have tab : ∀ u : Fin 35, u.val%5 ≠ 0 → u.val%7 ≠ 0 → u.val^12%35=1 := by decide
  have h : s^12%35=1 := by
    rw [Nat.pow_mod]
    exact tab ⟨s%35,by omega⟩ (by simp only; omega) (by simp only; omega)
  have he : (s:ℤ)^12%35=1 := by exact_mod_cast h
  rw [← pow_add, show 10+2=12 by rfl]
  omega

set_option maxHeartbeats 1200000 in
theorem transfer : ∀ (m s : ℕ), s % 5 ≠ 0 → s % 7 ≠ 0 →
  let D := 35 * (m : ℤ) - (s : ℤ) ^ 4
  D % 16 ≠ 0 → D % 16 ≠ 3 → D % 16 ≠ 12 →
  (∃ a b c : ℤ, D = a^2 + b^2 + c^2) →
  ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = m ∧ x+3*y+5*z = (s:ℤ)^2 := by
  intro m s h5 h7 D h0 h3 h12 hr
  obtain ⟨a,b,c,hd⟩ := hr
  have eq : D = 35*(m:ℤ)-((s:ℤ)^2)^2 := by dsimp [D]; ring
  change Done m ((s:ℤ)^2)
  by_contra hno
  have hc (x y z : ℤ) (h : D=x^2+y^2+z^2) := constrained (inverse s h5 h7) hno x y z (eq.symm.trans h)
  obtain ⟨k,hk,_,_,_⟩ := hc a b c hd
  have he : D = 19*k^2 := eq.trans hk
  have odd : k%2=1 := by
    have ht : ∀ u : ℤ, 0 ≤ u → u < 16 →
        (19*u^2)%16=0 ∨ (19*u^2)%16=3 ∨ (19*u^2)%16=12 ∨ u%2=1 := by
      intro u hl hu; interval_cases u <;> decide
    have hmod : D%16=(19*(k%16)^2)%16 := by
      rw [he]
      exact ((Int.mod_modEq k 16).symm.pow 2).mul_left 19
    have := ht (k%16) (by omega) (by omega)
    omega
  apply eliminate k odd
  · intro u hu
    have hfour : D=19*u^4 := by rw [he, show u^4=(u^2)^2 by ring,hu,sq_abs]
    have ht : ∀ v : ℤ, 0 ≤ v → v < 16 → (19*v^4)%16 = 0 ∨ (19*v^4)%16 = 3 := by
      intro v hl hv; interval_cases v <;> decide
    have hmod : D%16=(19*(u%16)^4)%16 := by
      rw [hfour]
      exact ((Int.mod_modEq u 16).symm.pow 4).mul_left 19
    have := ht (u%16) (by omega) (by omega)
    omega
  · intro x y z h
    obtain ⟨l,hl,hx,_,_⟩ := hc x y z (he.trans h)
    have hsq : k^2 = l^2 := by linarith only [hk,hl]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hkl|hkl <;> simpa [hkl] using hx

end SunTheory

theorem OMA.solution : OMA.R_oeis_a273294_R1_H4_R1.H2 := SunTheory.transfer
