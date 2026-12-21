import OMAReductions.R_Erdos699_erdos_699_R2
import Mathlib

-- Reduction Erdos699.erdos_699.R2.H2.R2 of step Erdos699.erdos_699.R2.H2
-- Credit: @sezryo

/-!
# A finite height reduction at the third column of Pascal's triangle

The first hypothesis is the positive integer estimate of Theorem A of
OpenAI, The abc conjecture (preprint, 11 December 2026), at epsilon 1/56.
The second is a finite test of remainders at prime powers. Its range
is enormous. Neither hypothesis is asserted here without proof.

The quadratic sum and the reflected identity adapt the factorization in
Plasma AI, Finitely many bad cubic triples assuming rational abc, and
The integer factorization used in the cubic abc proof (September 2026).
We give a quantitative bound in terms of four primitive sums, using
both orientations and cancelling the common factor in each estimate.

For K bounding height divided by radical for the primitive sums through
n^4, a missing common odd prime implies
4 gcd(j,n-j) (n-2) < 5 (6K)^7.
All calculations, including the passage to a finite interval from H1,
are done over the natural numbers.
-/

namespace OMA.R_Erdos699_erdos_699_R2_H2_R2
open Finset
open UniqueFactorizationMonoid (radical)

/-- The height threshold is six iterations of the base-two exponential.
The exponent on the radical is 57/56, stated without real powers. -/
def H1 : Prop :=
  let T := (fun m : ℕ => (2:ℕ)^m)^[6] (57*10^15)
  ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → a.Coprime b →
    z ≤ T ∨ z^56 ≤ radical (a*b*z)^57

/-- A finite test using only the maximal prime powers in n, n-1 and n-2. -/
def H2 : Prop :=
  let T := (fun m : ℕ => (2:ℕ)^m)^[6] (57*10^15)
  ∀ n j : ℕ, 4 ≤ j → 2*j < n → n < 2*(6*T)^7 →
    4*(j.gcd (n-j))*(n-2) < 5*(6*T)^7 →
    ∃ r < 3, ∃ p ∈ (n-r).primeFactors, 3 ≤ p ∧
      let q := p^((n-r).factorization p)
      3 < q ∧ r < j%q


lemma carry_implies_dvd {p n i e : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (he : 0 < e) (h : n % p ^ e < i % p ^ e) : p ∣ n.choose i := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hin (b := Nat.log p n + e + 1) (by omega)]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, ?_⟩⟩
  by_contra! hlt
  have hrem := Nat.add_mod i (n - i) (p ^ e)
  rw [Nat.add_sub_of_le hin, Nat.mod_eq_of_lt hlt] at hrem
  exact (Nat.not_le_of_lt h) (by rw [hrem]; exact Nat.le_add_right _ _)
private lemma no_level {n j p e r : ℕ} (hj : 4 ≤ j) (hjn : j ≤ n)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hr : r < 3)
    (hq : 3 < p^e) (hd : p^e ∣ n-r)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    j%p^e + (n-j)%p^e = r := by
  have he : 0 < e := Nat.pos_of_ne_zero
    (by intro h; rw [h,pow_zero] at hq; omega)
  have hres : n%p^e = r := by
    rw [show n = (n-r)+r by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
      zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : r < p^e)]
  have h₃ : p ∣ n.choose 3 := carry_implies_dvd hp (by omega) he
    (by rw [hres,Nat.mod_eq_of_lt hq]; omega)
  have hle : j%p^e ≤ r := by
    by_contra! h
    exact bad ⟨p,hp,hp3,Nat.dvd_gcd h₃ (carry_implies_dvd hp hjn he (by rwa [hres]))⟩
  have hle' : (n-j)%p^e ≤ r := by
    by_contra! h
    have h' := carry_implies_dvd hp (Nat.sub_le n j) he (by rwa [hres])
    rw [Nat.choose_symm hjn] at h'
    exact bad ⟨p,hp,hp3,Nat.dvd_gcd h₃ h'⟩
  have ha := Nat.add_mod j (n-j) (p^e)
  rw [Nat.add_sub_of_le hjn,hres] at ha
  by_cases ht : p^e ≤ j%p^e+(n-j)%p^e
  · rw [Nat.mod_eq_sub_mod ht, Nat.mod_eq_of_lt (by omega :
        j%p^e+(n-j)%p^e-p^e < p^e)] at ha
    omega
  rw [Nat.mod_eq_of_lt (lt_of_not_ge ht)] at ha
  exact ha.symm

theorem middle (n j : ℕ) (hj : 4 ≤ j) (he : n = 2*j) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra bad
  suffices hd : n-1 ∣ 3 by have := Nat.le_of_dvd (by decide) hd; omega
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp ha
  by_cases hz : a = 0
  · rw [hz,pow_zero]; exact one_dvd _
  have hp2 : p ≠ 2 := by
    intro h
    have h' : 2 ∣ n-1 := h ▸ (dvd_pow_self p hz).trans ha
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlo : p ≤ p^a := le_self_pow₀ hp.one_le hz
  by_cases hx : 3 < p^a
  · have hm := no_level hj (by omega : j ≤ n) hp hp3 (by decide : 1 < 3) hx ha bad
    rw [show n-j=j by omega] at hm
    omega
  rw [show p^a=3 by omega]

private theorem residue {n j c p r : ℕ} (hn : n = j+c) (hj : 4 ≤ j)
    (hr : r < 3) (hp : p.Prime) (hd : p ∣ n-r) (hmiss : ¬ p ∣ 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    ∃ a b : ℕ, a+b = r ∧ p ^ ((n-r).factorization p) ∣ j-a ∧
                         p ^ ((n-r).factorization p) ∣ c-b := by
  have hp3 : 3 < p := by
    by_contra! h
    exact hmiss (by have := hp.two_le; interval_cases p <;> decide)
  let e := (n-r).factorization p
  let q := p^e
  have hn0 : n-r ≠ 0 := by omega
  have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn0).mp hd
  have hq : 3 < q := lt_of_lt_of_le hp3 (le_self_pow₀ hp.one_le (by omega))
  have ha := no_level hj (by omega : j ≤ n) hp hp3.le hr (show 3 < p^e from hq)
    (Nat.ordProj_dvd (n-r) p) bad
  rw [show n-j=c by omega] at ha
  exact ⟨j%q,c%q,ha,⟨j/q,by change j-j%q=q*(j/q); have := Nat.mod_add_div j q; omega⟩,
    ⟨c/q,by change c-c%q=q*(c/q); have := Nat.mod_add_div c q; omega⟩⟩


private theorem supported_bound {a b : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b) (hb : 0 < b) :
    radical a ≤ b := by
  apply Nat.le_of_dvd hb
  apply (Nat.radical_dvd_iff hb.ne').2
  intro p hp
  obtain ⟨hpp,hd,-⟩ := Nat.mem_primeFactors.mp hp
  exact hpp.mem_primeFactors (h p hpp hd) hb.ne'

private theorem primitive {a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : a + b = z) :
    ∃ d x y w : ℕ, d = a.gcd b ∧ 0 < d ∧ 0 < x ∧ 0 < y ∧
      a = d*x ∧ b = d*y ∧ z = d*w ∧ x+y = w ∧ x.Coprime y := by
  have hd := Nat.gcd_pos_of_pos_left b ha
  have h₁ := Nat.gcd_dvd_left a b
  have h₂ := Nat.gcd_dvd_right a b
  refine ⟨_,_,_,_,rfl,hd,Nat.div_pos (Nat.le_of_dvd ha h₁) hd,
    Nat.div_pos (Nat.le_of_dvd hb h₂) hd,(Nat.mul_div_cancel' h₁).symm,
    (Nat.mul_div_cancel' h₂).symm,?_,rfl,Nat.coprime_div_gcd_div_gcd hd⟩
  rw [mul_add,Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂,he]

private theorem height_sum {N K a b z L : ℕ} (h : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ N → a.Coprime b →
      z ≤ K * radical (a*b*z))
    (ha : 0 < a) (hb : 0 < b) (he : a + b = z) (hz : z ≤ N) (hL : 0 < L)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a*b*z → p ∣ L) : z ≤ K * L * (a.gcd b) := by
  obtain ⟨d,x,y,w,hd,hp,hx,hy,h₁,h₂,h₃,het,hcop⟩ := primitive ha hb he
  have hw : w ≤ N := (Nat.le_of_dvd (by omega : 0 < z)
    (show w ∣ z from ⟨d,by rw [h₃,mul_comm]⟩)).trans hz
  have hl : radical (x*y*w) ≤ L := by
    apply supported_bound _ hL
    exact fun p pp hq => hs p pp (hq.trans ⟨d^3, by rw [h₁,h₂,h₃]; ring⟩)
  rw [h₃,← hd,mul_comm d]
  exact Nat.mul_le_mul_right _ ((h x y w hx hy het hw hcop).trans (Nat.mul_le_mul_left K hl))

/-- Keeping the second summand intact accounts for the entire common
divisor, even when it is very large. -/
private theorem height_keep {N K a b z L : ℕ} (h : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ N → a.Coprime b →
      z ≤ K * radical (a*b*z))
    (ha : 0 < a) (hb : 0 < b) (he : a + b = z) (hz : z ≤ N) (hL : 0 < L)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a*z → p ∣ L) : z ≤ K * L * b := by
  obtain ⟨d,x,y,w,-,hp,hx,hy,h₁,h₂,h₃,het,hcop⟩ := primitive ha hb he
  have hw : w ≤ N := (Nat.le_of_dvd (by omega : 0 < z)
    (show w ∣ z from ⟨d,by rw [h₃,mul_comm]⟩)).trans hz
  have hl : radical (x*y*w) ≤ L*y := by
    apply supported_bound _ (by positivity)
    intro p pp hq
    rw [show x*y*w=x*w*y by ring, pp.dvd_mul] at hq
    exact pp.dvd_mul.mpr (hq.imp_left fun hq' =>
      hs p pp (hq'.trans ⟨d^2, by rw [h₁,h₃]; ring⟩))
  calc
    z = d*w := h₃
    _ ≤ d*(K*(L*y)) := Nat.mul_le_mul_left _
      ((h x y w hx hy het hw hcop).trans (Nat.mul_le_mul_left K hl))
    _ = K*L*b := by rw [h₂]; ring


private lemma gcd_sq {x y : ℕ} (hx : 0 < x) :
    Nat.gcd (x^2) (y^2) = (Nat.gcd x y)^2 := by
  have h := Nat.gcd_pos_of_pos_left y hx
  have hcop := ((Nat.coprime_div_gcd_div_gcd h).pow_left 2).pow_right 2
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  conv_lhs => lhs; rw [← h₁]
  conv_lhs => rhs; rw [← h₂]
  rw [mul_pow,mul_pow,Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]

/-- Cancel a full prime power from a row factor. -/
private lemma remove_power {p a b m : ℕ} (hp : p.Prime)
    (hm : 0 < m) (he : m = a*b) (hd : p ∣ b)
    (hq : p ^ (m.factorization p) ∣ a) : False := by
  have hw : 0 < p ^ m.factorization p := pow_pos hp.pos _
  have hc : p ^ (m.factorization p) * p ∣ m := (Nat.mul_dvd_mul hq hd).trans (dvd_of_eq he.symm)
  have heq := hc.trans (dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self m p).symm)
  exact Nat.not_dvd_ordCompl hp hm.ne' ((Nat.mul_dvd_mul_iff_left hw).mp heq)

private lemma coprime_offset {a b r : ℕ} (ha : a ∣ r) (hb : b ∣ r-1) (hr : 0 < r) :
    a.Coprime b :=
  Nat.Coprime.of_dvd_left ha (Nat.Coprime.of_dvd_right hb
    ((Nat.coprime_self_sub_right hr).mpr (Nat.coprime_one_right _)))

private lemma split_row {n j c : ℕ} (hn : n = j+c) (_hj : 1 ≤ j) (hc : 1 ≤ c) :
    Nat.gcd (n-1) j * Nat.gcd (n-1) c = Nat.gcd (n-1) (j*c) := by
  have hd : Nat.gcd (n-1) j ∣ c-1 := by
    rw [show c-1 = (n-1)-j by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hcp := coprime_offset (Nat.gcd_dvd_right (n-1) c) hd hc
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (hcp.symm.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_left _ _)) (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  · exact gcd_mul_dvd_mul_gcd (n-1) j c

private lemma gcd_diff {a b : ℕ} (hab : a ≤ b) (hc : a.Coprime b) :
    (b-a).Coprime (a*b) :=
  ((Nat.coprime_sub_self_left hab).mpr hc.symm).mul_right
    ((Nat.coprime_self_sub_left hab).mpr hc)

private lemma diff_two {a b v y B : ℕ} (hab : a ≤ b)
    (hcop : a.Coprime b) (hv : v = a+b) (hy : B*y = b-a) : Nat.gcd y v ∣ 2 := by
  have h : Nat.gcd y v ∣ B*y := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rw [hy] at h
  have hh : Nat.gcd y v ∣ v - (b-a) := Nat.dvd_sub (Nat.gcd_dvd_right _ _) h
  rw [show v - (b-a) = 2*a by omega] at hh
  have ha : a.Coprime v := by rw [hv, Nat.coprime_self_add_right]; exact hcop
  exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right y v) ha.symm).dvd_of_dvd_mul_right hh

private lemma small_gcd {l y s v : ℕ} (hy : 0 < y) (hls : l.Coprime s)
    (hlv : l.Coprime v) (hys : y.Coprime s) (hyv : Nat.gcd y v ∣ 2) :
    Nat.gcd (l*y^2) (s*v^2) ≤ 4 := by
  rw [(hls.mul_right (hlv.pow_right 2)).gcd_mul_left_cancel,
    (hys.pow_left 2).symm.gcd_mul_left_cancel_right,gcd_sq hy]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (by decide : 0 < 2) hyv) 2


/-- The quotients remaining after removal of the admissible factors
are supported entirely on two and three in the absence of a common odd prime. -/
private theorem support {n j c g B M v D l U V t H : ℕ}
    (hn : n = j+c) (hj : 4 ≤ j) (hc : 4 ≤ c)
    (hH : H = 6)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j))
    (hg : g = j.gcd c) (hv : n = g*v)
    (hD : D = (n-1).gcd (j*c)) (hl : n-1 = D*l)
    (hB : B = (j-1).gcd (c-1)) (hM : n-2 = B*M)
    (hU : U = M.gcd (j/g)) (hV : V = M.gcd (c/g))
    (ht : M = U*V*t) : ∀ p : ℕ, p.Prime → p ∣ v*l*t → p ∣ H := by
  intro p hp hd
  rw [hH]
  by_contra hmiss
  rw [hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (hd|hd)|hd
  · have hd' : p ∣ n-0 := by rw [Nat.sub_zero]; exact hd.trans ⟨g,by rw [hv,mul_comm]⟩
    obtain ⟨a,b,ha,h₁,h₂⟩ := residue hn hj (by decide : 0 < 3) hp hd' hmiss bad
    rw [show a = 0 by omega, Nat.sub_zero,Nat.sub_zero] at h₁
    rw [show b = 0 by omega, Nat.sub_zero,Nat.sub_zero] at h₂
    exact remove_power hp (by omega) hv hd ((Nat.dvd_gcd h₁ h₂).trans (dvd_of_eq hg.symm))
  · have hd' : p ∣ n-1 := hd.trans ⟨D,by rw [hl,mul_comm]⟩
    obtain ⟨a,b,ha,h₁,h₂⟩ := residue hn hj (by decide : 1 < 3) hp hd' hmiss bad
    apply remove_power hp (by omega) hl hd
    rw [hD]
    apply Nat.dvd_gcd (Nat.ordProj_dvd _ _)
    rcases (show a=0 ∨ b=0 by omega) with rfl|rfl
    · exact dvd_mul_of_dvd_left (by simpa using h₁) _
    · exact dvd_mul_of_dvd_right (by simpa using h₂) _
  · have he : n-2 = B*(U*V)*t := by rw [hM,ht]; ring
    have hd' : p ∣ n-2 := hd.trans ⟨B*(U*V),by rw [he,mul_comm]⟩
    obtain ⟨a,b,ha,h₁,h₂⟩ := residue hn hj (by decide : 2 < 3) hp hd' hmiss bad
    have hcg : p.Coprime g := by
      rw [hp.coprime_iff_not_dvd]
      intro h
      have h₂' : p ∣ 2 := by
        have hnn : p ∣ n := h.trans ⟨v,hv⟩
        simpa [show n-(n-2)=2 by omega] using Nat.dvd_sub hnn hd'
      exact hmiss (h₂'.trans (by decide : 2 ∣ 6))
    have hjg : g ∣ j := hg ▸ Nat.gcd_dvd_left j c
    have hcg' : g ∣ c := hg ▸ Nat.gcd_dvd_right j c
    have hM0 : 0 < M := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hM; omega)
    have hdM : M ∣ n-2 := ⟨B,by rw [hM,mul_comm]⟩
    have hq := Nat.ordProj_dvd_ordProj_of_dvd (by omega : n-2 ≠ 0) hdM p
    rcases (show a=0 ∨ (a=1 ∧ b=1) ∨ b=0 by omega) with rfl|⟨rfl,rfl⟩|rfl
    · apply remove_power hp hM0 ht hd
      apply dvd_mul_of_dvd_left
      rw [hU]
      apply Nat.dvd_gcd (Nat.ordProj_dvd _ _)
      apply (hcg.pow_left _).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' hjg]
      exact hq.trans (by simpa using h₁)
    · apply remove_power hp (by omega) he hd
      apply dvd_mul_of_dvd_left
      rw [hB]
      exact Nat.dvd_gcd h₁ h₂
    · apply remove_power hp hM0 ht hd
      apply dvd_mul_of_dvd_right
      rw [hV]
      apply Nat.dvd_gcd (Nat.ordProj_dvd _ _)
      apply (hcg.pow_left _).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' hcg']
      exact hq.trans (by simpa using h₂)


private lemma elementary_bounds {j c n : ℕ} (hj : 4 ≤ j) (hc : j < c)
    (hn : n = j+c) :
    (n-1)*(c-j)^2 + (j-1)*(c-1)*n^2 = j*c*(n-2)^2 ∧
    4*(c-j)*(j-1)*(c-1) < (n-1)*(n-2)^2 ∧
    2*(j*c) ≤ (n-1)*(n-2) ∧ j*c ≤ 2*((j-1)*(c-1)) := by
  obtain ⟨a,ha⟩ : ∃ a, j=a+4 := ⟨j-4,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, c=b+j+1 := ⟨c-j-1,by omega⟩
  rw [show n-1=2*a+b+8 by omega, show n-2=2*a+b+7 by omega,
    show c-j=b+1 by omega, show j-1=a+3 by omega, show c-1=b+a+4 by omega,
    hn,hb,ha]
  constructor
  · ring
  · refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega

private lemma first_sum {n g v D l B U V t K H : ℕ}
    (hn : 9 ≤ n) (hg : 0 < g) (hd : 0 < D) (hb : 0 < B) (hu : 0 < U) (hw : 0 < V)
    (hp : 0 < H) (h₀ : n = g*v) (h₁ : n-1 = D*l) (h₂ : n-2 = B*(U*V*t))
    (hs : ∀ p : ℕ, p.Prime → p ∣ v*l*t → p ∣ H) (hK : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ n^4 → a.Coprime b →
      z ≤ K * radical (a*b*z)) : l*t ≤ K*H*g := by
  have he : n*(n-2)+1 = (n-1)^2 := by
    rw [show n-1=n-2+1 by omega]
    conv_lhs => lhs; lhs; rw [show n=n-2+2 by omega]
    ring
  have hsize : (n-1)^2 ≤ n^4 := by gcongr <;> omega
  have h := height_keep hK (by have : 0 < n-2 := (by omega); positivity) (by decide : 0 < 1)
    he hsize (by positivity : 0 < H*g*D*B*U*V) (by
      intro p pp
      have hsp := hs p pp
      rw [pow_two,h₁,h₂,h₀]
      simp only [pp.dvd_mul] at hsp ⊢
      tauto)
  rw [mul_one] at h
  refine Nat.le_of_mul_le_mul_left (c := (n-1)^2) ?_ (by have : 0 < n-1 := (by omega); positivity)
  calc
    (n-1)^2*(l*t) ≤ K*(H*g*D*B*U*V)*(l*t) := Nat.mul_le_mul_right _ h
    _ = (n-1)*(n-2)*(K*H*g) := by rw [h₁,h₂]; ring
    _ ≤ (n-1)^2*(K*H*g) := by rw [pow_two]; gcongr; omega

private lemma second_sum {n j c g B D M l v t U V x y s K H : ℕ}
    (hj : 4 ≤ j) (hc : j < c) (hn : n=j+c)
    (hg : 0 < g) (hb : 0 < B) (hd : 0 < D) (_hm : 0 < M) (hl : 0 < l)
    (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) (ha : 0 < s) (hp : 0 < H)
    (h₀ : n = g*v) (h₁ : n-1 = D*l) (h₂ : n-2 = B*M) (ht : M = U*V*t)
    (hxy : j*c = D*g^2*x) (hys : c-j = g*B*y) (hsj : (j-1)*(c-1)=D*B^2*s)
    (hdiv : U*V ∣ x) (hs : ∀ p : ℕ, p.Prime → p ∣ v*l*t → p ∣ H) (hK : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ n^4 → a.Coprime b →
      z ≤ K * radical (a*b*z))
    (hgc : Nat.gcd (l*y^2) (s*v^2) ≤ 4) : g*B ≤ K*H*l := by
  obtain ⟨hraw,hineq,-⟩ := elementary_bounds hj hc hn
  have he : l*y^2+s*v^2=x*M^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < D*g^2*B^2 by positivity)
    calc
      _ = (n-1)*(c-j)^2 + (j-1)*(c-1)*n^2 := by rw [h₁,hys,hsj,h₀]; ring
      _ = j*c*(n-2)^2 := hraw
      _ = _ := by rw [hxy,h₂]; ring
  have hx' : x ≤ n*n := (Nat.le_of_dvd (by have : 0 < c := (by omega); positivity : 0 < j*c)
    (show x ∣ j*c from ⟨D*g^2, by rw [hxy,mul_comm]⟩)).trans (by gcongr <;> omega)
  have hm' : M ≤ n := (Nat.le_of_dvd (by omega : 0 < n-2)
    (show M ∣ n-2 from ⟨B, by rw [h₂,mul_comm]⟩)).trans (by omega)
  have hsize : x*M^2 ≤ n^4 := by
    rw [show n^4=n*n*n^2 by ring]
    gcongr
  have hs' : ∀ p : ℕ, p.Prime → p ∣ l*y^2*(s*v^2)*(x*M^2) → p ∣ H*x*y*s := by
    intro p pp
    have hsp := hs p pp
    have hdx : p ∣ U*V → p ∣ x := fun h => h.trans hdiv
    rw [ht]
    simp only [pow_two,pp.dvd_mul] at hsp hdx ⊢
    tauto
  have h := height_sum hK (by positivity) (by positivity) he hsize (by positivity) hs'
  have hle : M^2 ≤ 4*(K*H)*y*s := by
    refine Nat.le_of_mul_le_mul_left ?_ hx
    calc
      _ ≤ _ := h
      _ ≤ K*(H*x*y*s)*4 := Nat.mul_le_mul_left _ hgc
      _ = _ := by ring
  have hlt : g*B*(4*y*s) < l*M^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := D*B^2)
    calc
      _ = 4*(c-j)*(j-1)*(c-1) := by
        rw [show 4*(c-j)*(j-1)*(c-1)=4*(c-j)*((j-1)*(c-1)) by ring,hys,hsj]
        ring
      _ < (n-1)*(n-2)^2 := hineq
      _ = _ := by rw [h₁,h₂]; ring
  refine Nat.le_of_mul_le_mul_right (c := 4*y*s) ?_ (by positivity)
  exact hlt.le.trans ((Nat.mul_le_mul_left l hle).trans_eq (by ring))

private lemma factor_pos {d a : ℕ} (h : 0 < a) (hd : d ∣ a) :
    ∃ z : ℕ, 0 < z ∧ a=d*z := by
  obtain ⟨z,hz⟩ := hd
  exact ⟨z,Nat.pos_of_ne_zero (by intro hp; rw [hp,mul_zero] at hz; omega),hz⟩

private lemma orientation {j c n g B d e U V : ℕ} (hn : n=j+c) (hj : 4 ≤ j)
    (hc : 4 ≤ c) (hgn : g ∣ n) (hBj : B ∣ j-1) (hBn : B ∣ n-2)
    (hd : d ∣ n-1) (he : e ∣ n-1) (hdj : d ∣ j) (hec : e ∣ c)
    (hU : U ∣ n-2) (hV : V ∣ n-2) (hUj : g*U ∣ j) (hVc : g*V ∣ c) :
    ∃ a k X Z : ℕ, 0 < a ∧ 0 < k ∧ 0 < X ∧ 0 < Z ∧
       j=g*d*U*a ∧ n+j-2=e*U*k ∧ j-1=B*e*X ∧ j-2=V*Z := by
  have he' : e ∣ j-1 := by rw [show j-1=n-1-c by omega]; exact Nat.dvd_sub he hec
  have hu : U ∣ j := (dvd_mul_left _ g).trans hUj
  have hw : V ∣ c := (dvd_mul_left _ g).trans hVc
  have hdu := coprime_offset hd (by simpa [Nat.sub_sub] using hU : U ∣ n-1-1) (by omega)
  have heu := coprime_offset he (by simpa [Nat.sub_sub] using hU : U ∣ n-1-1) (by omega)
  have heb := coprime_offset he (by simpa [Nat.sub_sub] using hBn : B ∣ n-1-1) (by omega)
  have hdg := (coprime_offset hgn hd (by omega)).symm
  have hdiv : g*d*U ∣ j := by
    rw [show g*d*U=d*(g*U) by ring]
    exact (hdg.mul_right hdu).mul_dvd_of_dvd_of_dvd hdj hUj
  have hdiv' : e*U ∣ n+j-2 := by
    apply heu.mul_dvd_of_dvd_of_dvd
    · rw [show n+j-2=(n-1)+(j-1) by omega]; exact dvd_add he he'
    · rw [show n+j-2=n-2+j by omega]; exact dvd_add hU hu
  have hv' : V ∣ j-2 := by rw [show j-2=n-2-c by omega]; exact Nat.dvd_sub hV hw
  obtain ⟨a,ha,h₁⟩ := factor_pos (by omega) hdiv
  obtain ⟨k,hk,h₂⟩ := factor_pos (by omega) hdiv'
  obtain ⟨X,hX,h₃⟩ := factor_pos (by omega) (heb.symm.mul_dvd_of_dvd_of_dvd hBj he')
  obtain ⟨Z,hZ,h₄⟩ := factor_pos (by omega) hv'
  exact ⟨a,k,X,Z,ha,hk,hX,hZ,h₁,h₂,h₃,h₄⟩

private lemma reflected_raw {j c n : ℕ} (hn : n=j+c) (hj : 4 ≤ j) (hc : 4 ≤ c) :
    (n-1)^2*j*(j-2)+c*(n+j-2)=n*(n-2)*(j-1)^2 ∧
    (n+j-2)*(n+c-2) = j*c+2*(n-1)*(n-2) := by
  obtain ⟨a,ha⟩ : ∃ a, j=a+4 := ⟨j-4,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, c=b+4 := ⟨c-4,by omega⟩
  rw [show n-1=a+b+7 by omega, show n-2=a+b+6 by omega, show j-2=a+2 by omega,
    show j-1=a+3 by omega, show n+j-2=2*a+b+10 by omega, show n+c-2=a+2*b+10 by omega,
    hn,ha,hb]
  constructor <;> ring

private lemma reflected {j c n g B d e U V l v t a b k X Z K H : ℕ}
    (hn : n=j+c) (hj : 4 ≤ j) (hc : 4 ≤ c)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hw : 0 < V)
    (h₀ : n=g*v) (h₁ : n-1=d*e*l) (h₂ : n-2=B*(U*V*t))
    (ha : j=g*d*U*a) (hb : c=g*e*V*b) (hk : n+j-2=e*U*k) (hX : j-1=B*e*X)
    (hZ : j-2=V*Z) (hL : 0 < l) (hd : 0 < d) (hA : 0 < a) (hB : 0 < b)
    (hkp : 0 < k) (hxp : 0 < X) (hzp : 0 < Z) (hbp : 0 < B)
    (hp : 0 < H) (hs : ∀ p : ℕ, p.Prime → p ∣ v*l*t → p ∣ H) (hK : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ n^4 → a.Coprime b →
      z ≤ K * radical (a*b*z)) :
    t*B^3*v*X^2 ≤ K*H*a*b*k*B*d*X*Z := by
  have first : g*e^2*U*V*(l^2*a*d^3*Z)=(n-1)^2*j*(j-2) := by
    rw [h₁,hZ,ha]; ring
  have second : g*e^2*U*V*(b*k)=c*(n+j-2) := by rw [hk,hb]; ring
  have third : g*e^2*U*V*(t*B^3*v*X^2)=n*(n-2)*(j-1)^2 := by
    rw [h₂,hX,h₀]; ring
  have heq : l^2*a*d^3*Z+b*k=t*B^3*v*X^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g*e^2*U*V by positivity)
    rw [mul_add,first,second,third]
    exact (reflected_raw hn hj hc).1
  have hsize : t*B^3*v*X^2 ≤ n^4 := by
    calc
      _ ≤ g*e^2*U*V*(t*B^3*v*X^2) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = n*(n-2)*(j-1)^2 := third
      _ ≤ n^4 := by rw [show n^4=n*n*n^2 by ring]; gcongr <;> omega
  have hsup : ∀ p : ℕ, p.Prime → p ∣ l^2*a*d^3*Z*(t*B^3*v*X^2) → p ∣ H*a*d*Z*B*X := by
    intro p pp
    have hsp := hs p pp
    simp only [pow_succ,pow_zero,one_mul,pp.dvd_mul,or_self] at hsp ⊢
    grind only
  exact (height_keep hK (by positivity) (by positivity) heq hsize (by positivity) hsup).trans_eq (by ring)


private lemma paired {P a b d e k k' X X' Z Z' t l v g B R L D n s : ℕ}
    (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hD : 0 < D)
    (hg : 0 < g) (hl : 0 < l) (hR : 0 < R) (hs : 0 < s)
    (hn : n=g*v) (h₁ : n-1=D*l) (hd : D=d*e)
    (hr : R=g^2*(a*b)) (hL : L=l*t*B)
    (hk : k*k'=R+2*L) (hX : s=X*X') (hZ : Z*Z'<R*D)
    (h : t*B^3*v*X^2 ≤ P*a*b*k*B*d*X*Z)
    (h' : t*B^3*v*X'^2 ≤ P*b*a*k'*B*e*X'*Z') :
    g^2*L^2*B^2*s < P^2*R^3*(R+2*L) := by
  have hhi : (t*B^3*v*s)^2 < P^2*(a*b)^2*(R+2*L)*B^2*D*s*(R*D) := by
    calc
      _ = (t*B^3*v*X^2)*(t*B^3*v*X'^2) := by rw [hX]; ring
      _ ≤ _ := Nat.mul_le_mul h h'
      _ = P^2*(a*b)^2*(R+2*L)*B^2*D*s*(Z*Z') := by rw [hd,hX,← hk]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hZ (by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a := B^2*s*n^2)
  calc
    _ = g^4*l^2*(t*B^3*v*s)^2 := by rw [hn,hL]; ring
    _ < g^4*l^2*(P^2*(a*b)^2*(R+2*L)*B^2*D*s*(R*D)) :=
      Nat.mul_lt_mul_of_pos_left hhi (by positivity)
    _ = B^2*s*(n-1)^2*(P^2*R^3*(R+2*L)) := by rw [h₁,hr]; ring
    _ ≤ _ := by gcongr; omega

private lemma combine {g l t B R L s P n u : ℕ}
    (hg : 0 < g) (_hr : 0 < R) (hL : 0 < L) (ht : 0 < t) (hb : 0 < B)
    (h₂ : n-2=B*(u*t)) (hdef : L=l*t*B)
    (hR : 2*R ≤ L) (hs : R*u ≤ 2*(B^2*s))
    (h : g^2*L^2*B^2*s < P^2*R^3*(R+2*L))
    (h₁ : l*t ≤ P*g) (h₀ : g*B ≤ P*l) :
    4*g*(n-2) < 5*P^7 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul,zero_mul] at hdef; omega)
  have htb : t*B ≤ P^2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hg hl)
    calc
      _ = (l*t)*(g*B) := by ring
      _ ≤ _ := Nat.mul_le_mul h₁ h₀
      _ = _ := by ring
  have hd : 4*R^2 ≤ L^2 := by
    rw [show 4*R^2=(2*R)^2 by ring]
    exact Nat.pow_le_pow_left hR 2
  have hq : 2*(R+2*L) ≤ 5*L := by omega
  have hpair : 8*R^2*(R+2*L) ≤ 5*L^3 := by
    calc
      _ = 4*R^2*(2*(R+2*L)) := by ring
      _ ≤ _ := Nat.mul_le_mul hd hq
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := g*R*L^2)
  calc
    _ = 4*g^2*L^2*(R*u)*(t*B) := by rw [h₂]; ring
    _ ≤ 4*g^2*L^2*(2*(B^2*s))*(t*B) := by gcongr
    _ = 8*(t*B)*(g^2*L^2*B^2*s) := by ring
    _ < 8*(t*B)*(P^2*R^3*(R+2*L)) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = P^2*(t*B)*R*(8*R^2*(R+2*L)) := by ring
    _ ≤ P^2*(t*B)*R*(5*L^3) := Nat.mul_le_mul_left _ hpair
    _ = 5*P^2*R*L^2*l*(t*B)^2 := by rw [hdef]; ring
    _ ≤ 5*P^2*R*L^2*(l*t)*(t*B)^2 := by gcongr; exact Nat.le_mul_of_pos_right _ ht
    _ ≤ 5*P^2*R*L^2*(P*g)*(P^2)^2 := by gcongr
    _ = _ := by ring


private lemma coprime_factors {j c n g B D l s v y : ℕ}
    (hn : n=j+c) (hj : 4 ≤ j) (hc : j < c) (hy : 0 < y)
    (hg : g = j.gcd c) (hB : B = (j-1).gcd (c-1)) (hD : D = (n-1).gcd (j*c))
    (h₀ : n=g*v) (h₁ : n-1=D*l) (hs : (j-1)*(c-1)=D*B^2*s) (hy' : c-j=g*B*y) :
    Nat.gcd (l*y^2) (s*v^2) ≤ 4 := by
  have hgp : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hbp : 0 < B := by rw [hB]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hdp : 0 < D := by rw [hD]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hg' : g ∣ j := hg ▸ Nat.gcd_dvd_left j c
  have hg'' : g ∣ c := hg ▸ Nat.gcd_dvd_right j c
  have hB' : B ∣ j-1 := hB ▸ Nat.gcd_dvd_left (j-1) (c-1)
  have hB'' : B ∣ c-1 := hB ▸ Nat.gcd_dvd_right (j-1) (c-1)
  apply small_gcd hy
  · have he : j*c=D*(l+B^2*s) := by
      rw [mul_add,← h₁,← mul_assoc D (B^2),← hs,hn]
      obtain ⟨a,ha⟩ : ∃ a, j=a+1 := ⟨j-1,by omega⟩
      obtain ⟨b,hb⟩ : ∃ b, c=b+1 := ⟨c-1,by omega⟩
      rw [ha,hb,show a+1+(b+1)-1=a+b+1 by omega, Nat.add_sub_cancel,Nat.add_sub_cancel]
      ring
    have hcp : ((n-1)/D).Coprime (j*c/D) := by
      rw [hD]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
    rw [Nat.div_eq_of_eq_mul_right hdp h₁, Nat.div_eq_of_eq_mul_right hdp he,
      Nat.coprime_self_add_right] at hcp
    exact Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hcp
  · exact (coprime_offset (show v ∣ n from ⟨g,by rw [h₀,mul_comm]⟩)
      (show l ∣ n-1 from ⟨D,by rw [h₁,mul_comm]⟩) (by omega)).symm
  · have hab : ((j-1)/B).Coprime ((c-1)/B) := by
      rw [hB]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
    have hdiff : (c-1)/B-(j-1)/B=g*y := by
      apply Nat.eq_of_mul_eq_mul_left hbp
      rw [Nat.mul_sub, Nat.mul_div_cancel' hB'', Nat.mul_div_cancel' hB',
        show c-1-(j-1)=c-j by omega,hy']
      ring
    have hprod : (j-1)/B*((c-1)/B)=D*s := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hbp 2)
      calc
        _ = B*((j-1)/B)*(B*((c-1)/B)) := by ring
        _ = _ := by rw [Nat.mul_div_cancel' hB', Nat.mul_div_cancel' hB'',hs]; ring
    have hcp := gcd_diff (Nat.div_le_div_right (by omega)) hab
    rw [hdiff,hprod] at hcp
    exact Nat.Coprime.of_dvd_left (dvd_mul_left y g)
      (Nat.Coprime.of_dvd_right (dvd_mul_left s D) hcp)
  · have hcp : (j/g).Coprime (c/g) := by
      rw [hg]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
    apply diff_two (Nat.div_le_div_right hc.le) hcp (B := B)
    · apply Nat.eq_of_mul_eq_mul_left hgp
      rw [mul_add, Nat.mul_div_cancel' hg', Nat.mul_div_cancel' hg'', ← h₀,hn]
    · apply Nat.eq_of_mul_eq_mul_left hgp
      rw [Nat.mul_sub, Nat.mul_div_cancel' hg'', Nat.mul_div_cancel' hg',hy']
      ring


set_option maxHeartbeats 900000 in
/-- An unconditional lower bound on the finite height ratio that any
off-center exception at column three would require. -/
theorem cubic_height {n j c K : ℕ} (hn : n=j+c) (hj : 4 ≤ j) (hc : j<c)
    (hK : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ n^4 → a.Coprime b →
      z ≤ K * radical (a*b*z))
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    4*(j.gcd c)*(n-2) < 5*(K*6)^7 := by
  let H : ℕ := 6
  let g := j.gcd c
  let B := (j-1).gcd (c-1)
  let d := (n-1).gcd j
  let e := (n-1).gcd c
  let D := d*e
  have hH : 0 < H := by decide
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hB : 0 < B := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ (by omega)
  have hD : 0 < D := Nat.mul_pos hd he
  have hDeq : D = (n-1).gcd (j*c) := split_row hn (by omega) (by omega)
  have hgj : g ∣ j := Nat.gcd_dvd_left _ _
  have hgc : g ∣ c := Nat.gcd_dvd_right _ _
  have hBj : B ∣ j-1 := Nat.gcd_dvd_left _ _
  have hBc : B ∣ c-1 := Nat.gcd_dvd_right _ _
  have hgn : g ∣ n := by rw [hn]; exact dvd_add hgj hgc
  have hBn : B ∣ n-2 := by rw [show n-2=(j-1)+(c-1) by omega]; exact dvd_add hBj hBc
  have hDn : D ∣ n-1 := by rw [hDeq]; exact Nat.gcd_dvd_left _ _
  obtain ⟨v,hv,h₀⟩ := factor_pos (by omega) hgn
  obtain ⟨l,hl,h₁⟩ := factor_pos (by omega) hDn
  obtain ⟨M,hm,h₂⟩ := factor_pos (by omega) hBn
  let U := M.gcd (j/g)
  let V := M.gcd (c/g)
  have hu : 0 < U := Nat.gcd_pos_of_pos_left _ hm
  have hw : 0 < V := Nat.gcd_pos_of_pos_left _ hm
  have hUM : U ∣ M := Nat.gcd_dvd_left _ _
  have hVM : V ∣ M := Nat.gcd_dvd_left _ _
  have hUj : g*U ∣ j := (Nat.dvd_div_iff_mul_dvd hgj).mp (Nat.gcd_dvd_right _ _)
  have hVc : g*V ∣ c := (Nat.dvd_div_iff_mul_dvd hgc).mp (Nat.gcd_dvd_right _ _)
  have hMd : M ∣ n-2 := ⟨B,by rw [h₂,mul_comm]⟩
  have huc : U.Coprime V := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _)
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (Nat.coprime_div_gcd_div_gcd hg))
  obtain ⟨t,ht,ht'⟩ := factor_pos hm (huc.mul_dvd_of_dvd_of_dvd hUM hVM)
  have h₂' : n-2=B*(U*V*t) := h₂.trans (congrArg (B * ·) ht')
  have hsup : (∀ p : ℕ, p.Prime → p ∣ v*l*t → p ∣ H) := support hn hj (by omega) rfl bad rfl h₀ hDeq h₁
    rfl h₂ rfl rfl ht'
  have hgy : g*B ∣ c-j := (coprime_offset hgj hBj (by omega)).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hgc hgj) (by rw [show c-j=(c-1)-(j-1) by omega]; exact Nat.dvd_sub hBc hBj)
  obtain ⟨y,hy,hy'⟩ := factor_pos (by omega) hgy
  have hnc : n=c+j := by omega
  have hfc : 4 ≤ c := by omega
  obtain ⟨a,k,X,Z,ha,hk,hX,hZ,hj',hk',hX',hZ'⟩ :=
    orientation (d := d) (e := e) hn hj hfc hgn hBj hBn (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      (hUM.trans hMd) (hVM.trans hMd) hUj hVc
  obtain ⟨b,w,Y,T,hb,hw',hY,hT,hc',hwk,hY',hT'⟩ :=
    orientation (d := e) (e := d) hnc hfc hj hgn hBc hBn (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      (hVM.trans hMd) (hUM.trans hMd) hVc hUj
  let s := X*Y
  let x := U*V*(a*b)
  let R := g^2*(a*b)
  let L := l*t*B
  have hs : 0 < s := Nat.mul_pos hX hY
  have hx : 0 < x := Nat.mul_pos (Nat.mul_pos hu hw) (Nat.mul_pos ha hb)
  have hr : 0 < R := Nat.mul_pos (pow_pos hg _) (Nat.mul_pos ha hb)
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hl ht) hB
  have hs' : (j-1)*(c-1)=D*B^2*s := by rw [hX',hY']; unfold D s; ring
  have hx' : j*c=D*g^2*x := by rw [hj',hc']; unfold D x; ring
  have hR' : j*c=D*R*(U*V) := by rw [hx']; unfold R x; ring
  have hgcd := coprime_factors hn hj hc hy rfl rfl hDeq h₀ h₁ hs' hy'
  have hsmall := first_sum (by omega) hg hD hB hu hw hH h₀ h₁ h₂' hsup hK
  have hbig := second_sum hj hc hn hg hB hD hm hl hv hx hy hs hH h₀ h₁ h₂ ht' hx' hy'
    hs' (dvd_mul_right _ _) hsup hK hgcd
  have hP : 0 < K*H := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,zero_mul] at hsmall
    exact (Nat.mul_pos hl ht).not_ge hsmall)
  have hr₁ := reflected hn hj hfc hg he hu hw h₀ h₁ h₂' hj' hc' hk' hX' hZ'
    hl hd ha hb hk hX hZ hB hH hsup hK
  have hr₂ := reflected hnc hfc hj hg hd hw hu h₀
    (by rw [mul_comm e d]; exact h₁ : n-1=e*d*l)
    (by rw [mul_comm V U]; exact h₂' : n-2=B*(V*U*t)) hc' hj' hwk hY' hT'
    hl he hb ha hw' hY hT hB hH hsup hK
  have hkw : k*w=R+2*L := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hD (Nat.mul_pos hu hw))
    calc
      _ = (n+j-2)*(n+c-2) := by rw [hk',hwk]; unfold D; ring
      _ = j*c+2*(n-1)*(n-2) := (reflected_raw hn hj hfc).2
      _ = _ := by rw [hR',h₁,h₂']; unfold L; ring
  have hZT : Z*T<R*D := by
    apply Nat.lt_of_mul_lt_mul_left (a := U*V)
    calc
      _ = (j-2)*(c-2) := by rw [hZ',hT']; ring
      _ < j*c := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      _ = _ := by rw [hR']; ring
  have hpair := paired hP ha hb hB hD hg hl hr hs h₀ h₁ rfl rfl (rfl : L=l*t*B)
    hkw rfl hZT hr₁ hr₂
  obtain ⟨-,-,hi,hi'⟩ := elementary_bounds hj hc hn
  have hrl : 2*R ≤ L := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hD (Nat.mul_pos hu hw))
    calc
      _ = 2*(j*c) := by rw [hR']; ring
      _ ≤ (n-1)*(n-2) := hi
      _ = _ := by rw [h₁,h₂']; unfold L; ring
  have hrs : R*(U*V) ≤ 2*(B^2*s) := by
    refine Nat.le_of_mul_le_mul_left ?_ hD
    calc
      _ = j*c := by rw [hR']; ring
      _ ≤ 2*((j-1)*(c-1)) := hi'
      _ = _ := by rw [hs']; ring
  exact combine hg hr hL ht hB h₂' rfl hrl hrs hpair hsmall hbig

private lemma height_of_estimate {T K n : ℕ} (ht : 4 ≤ T)
    (h : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → a.Coprime b →
      z ≤ T ∨ z^56 ≤ radical (a*b*z)^57) (hk : T ≤ K) (hn : n ≤ K^14) : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ n^4 → a.Coprime b →
      z ≤ K * radical (a*b*z) := by
  intro a b z ha hb he hz hc
  have hp := Nat.radical_pos (a*b*z)
  have hk' : 0 < K := by omega
  rcases h a b z ha hb he hc with hlow|hhigh
  · exact hlow.trans (hk.trans (Nat.le_mul_of_pos_right K hp))
  by_cases hle : z ≤ radical (a*b*z)
  · exact hle.trans (Nat.le_mul_of_pos_left _ hk')
  apply (Nat.pow_le_pow_iff_left (by decide : 56 ≠ 0)).mp
  have hm : radical (a*b*z) ≤ K^56 := by
    calc
      _ ≤ z := le_of_not_ge hle
      _ ≤ n^4 := hz
      _ ≤ (K^14)^4 := Nat.pow_le_pow_left hn 4
      _ = _ := by rw [← pow_mul]
  calc
    _ ≤ _ := hhigh
    _ = radical (a*b*z) * radical (a*b*z)^56 := by exact pow_succ' _ 56
    _ ≤ K^56*radical (a*b*z)^56 := Nat.mul_le_mul_right _ hm
    _ = _ := (mul_pow _ _ _).symm

private lemma choose_height {T A n : ℕ} (ht : 4 ≤ T) (ha : 0 < A)
    (hn : 4*A^14*T^7 ≤ n) (he : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → a.Coprime b →
      z ≤ T ∨ z^56 ≤ radical (a*b*z)^57) :
    ∃ K : ℕ, (∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → z ≤ n^4 → a.Coprime b →
      z ≤ K * radical (a*b*z)) ∧ 2*(K*A)^7 ≤ n := by
  let k := Nat.nthRoot 14 n
  have hk : k^14 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hk' : n < (k+1)^14 := Nat.lt_pow_nthRoot_add_one (by decide) n
  refine ⟨max T (k+1),height_of_estimate ht he (le_max_left _ _)
    (hk'.le.trans (Nat.pow_le_pow_left (le_max_right _ _) 14)),?_⟩
  rcases le_total (k+1) T with hl|hl
  · rw [max_eq_left hl]
    calc
      _ = 2*A^7*T^7 := by ring
      _ ≤ 4*A^14*T^7 := by gcongr <;> omega
      _ ≤ n := hn
  · rw [max_eq_right hl]
    have hkp : k+1 ≤ 2*k := by omega
    have ht' : 2^14 ≤ T^7 := (by decide : 2^14 ≤ (4:ℕ)^7).trans (Nat.pow_le_pow_left ht 7)
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 4*A^14*(k+1)^14 := by ring
      _ ≤ 4*A^14*(2*k)^14 := by gcongr
      _ = 4*A^14*2^14*k^14 := by ring
      _ ≤ 4*A^14*T^7*n := by gcongr
      _ ≤ n*n := Nat.mul_le_mul_right _ hn
      _ = _ := (pow_two _).symm

private theorem stable_lower (k x : ℕ) (hx : 72 ≤ x) :
    72 ≤ (fun m : ℕ => (2:ℕ)^m)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (by decide : 72 ≤ (2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem finite_bound {T n j : ℕ} (ht : 72 ≤ T)
    (he : ∀ a b z : ℕ, 0 < a → 0 < b → a+b=z → a.Coprime b →
      z ≤ T ∨ z^56 ≤ radical (a*b*z)^57)
    (hj : 4 ≤ j) (hn : 2*j < n)
    (bad : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    n < 2*(6*T)^7 ∧ 4*(j.gcd (n-j))*(n-2) < 5*(6*T)^7 := by
  have hg : 4*(n-2) ≤ 4*(j.gcd (n-j))*(n-2) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (by omega)))
  have hh : n ≤ T^14 := by
    by_contra! h
    have hw : 4*(6:ℕ)^14*T^7 ≤ n := by
      calc
        _ ≤ T^7*T^7 := Nat.mul_le_mul_right _ ((by decide : 4*(6:ℕ)^14 ≤ 72^7).trans
          (Nat.pow_le_pow_left ht 7))
        _ = T^14 := by ring
        _ ≤ n := h.le
    obtain ⟨K,hK,hsize⟩ := choose_height (by omega) (by decide : 0 < 6) hw he
    have hsmall := cubic_height (by omega : n=j+(n-j)) hj (by omega) hK bad
    omega
  have hk := height_of_estimate (by omega) he le_rfl hh
  have h := cubic_height (by omega : n=j+(n-j)) hj (by omega) hk bad
  rw [mul_comm T 6] at h
  exact ⟨by omega,h⟩

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2.H2 := by
  intro h₁ h₂ n j hj hn
  by_cases he : n=2*j
  · exact middle n j hj he
  by_contra bad
  have ht := stable_lower 6 (57*10^15) (by decide)
  obtain ⟨hsmall,hg⟩ := finite_bound ht h₁ hj (by omega : 2*j < n) bad
  obtain ⟨r,hr,p,hp,hp3,hq,hj'⟩ := h₂ n j hj (by omega) hsmall hg
  have hm := no_level hj (by omega : j ≤ n) (Nat.prime_of_mem_primeFactors hp) hp3 hr
    hq (Nat.ordProj_dvd (n-r) p) bad
  exact hj'.not_ge ((Nat.le_add_right _ _).trans_eq hm)


end OMA.R_Erdos699_erdos_699_R2_H2_R2
