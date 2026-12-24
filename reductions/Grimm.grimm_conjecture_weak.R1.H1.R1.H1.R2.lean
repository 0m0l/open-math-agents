import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1
import Mathlib

/-
A prime-power separation test via primitive abc exceptions.

H1 is the large-height radical-square consequence of log_radical_bound
at η = 1/3 in OpenAI, openai/math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, lean/ComparatorChallenges/EffectiveABC.lean.
The displayed integer threshold is 3 ^ heightThreshold(1/3).
H2 is an unresolved finite search range. No feasibility claim is made.
The bridge below proves that any two candidate rows force a primitive
abc exception with radical squared strictly below its largest entry.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2

private lemma radbound {p q e f u v a b c : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hb : 0 < b)
    (he : 0 < e) (hf : 0 < f)
    (ha : a ∣ p^e*u) (hc : c ∣ q^f*v) :
    (a*b*c).primeFactors.prod id ≤ p*q*(u*v)*b := by
  apply Nat.le_of_dvd (by positivity)
  apply (Nat.prod_primeFactors_dvd_iff (by positivity)).2
  have sub := Nat.primeFactors_mono
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul ha (dvd_refl b)) hc)
    (show (p^e*u)*b*(q^f*v) ≠ 0 by positivity)
  apply sub.trans
  simp only [Nat.primeFactors_mul (by positivity : p^e*u*b ≠ 0) (by positivity : q^f*v ≠ 0),
    Nat.primeFactors_mul (by positivity : p^e*u ≠ 0) hb.ne',
    Nat.primeFactors_mul (by positivity : p^e ≠ 0) hu.ne',
    Nat.primeFactors_mul (by positivity : q^f ≠ 0) hv.ne',
    Nat.primeFactors_pow p he.ne', Nat.primeFactors_pow q hf.ne',
    Nat.primeFactors_mul (by positivity : p*q*(u*v) ≠ 0) hb.ne',
    Nat.primeFactors_mul (by positivity : p*q ≠ 0) (by positivity : u*v ≠ 0),
    Nat.primeFactors_mul hp.ne' hq.ne', Nat.primeFactors_mul hu.ne' hv.ne']
  intro z hz
  simp only [Finset.mem_union] at hz ⊢
  tauto

private lemma ordered {T n k p q e f u v : ℕ}
    (abc : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → T ≤ a+b →
      a+b ≤ ((a*b*(a+b)).primeFactors.prod id)^2)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (he : 0 < e) (hf : 0 < f) (pk : p ≤ k) (qk : q ≤ k)
    (hk : k^12 < n) (huv : (u*v)^4 < n)
    (lo : n ≤ p^e*u) (hi : q^f*v < n+k) (ord : p^e*u < q^f*v) :
    n ≤ k*T := by
  let x := p^e*u
  let y := q^f*v
  let d := y-x
  have hd : 0 < d := Nat.sub_pos_of_lt ord
  have hxy : x + d = y := Nat.add_sub_of_le ord.le
  have dk : d ≤ k := by unfold d y x; omega
  let g := x.gcd d
  let a := x/g
  let b := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hd
  have hga : g*a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x d)
  have hgb : g*b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right x d)
  have hgc : g*(a+b) = y := by rw [mul_add,hga,hgb,hxy]
  have hx : 0 < x := by dsimp [x]; positivity
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hga.symm ▸ hx : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hgb.symm ▸ hd : 0 < g*b)
  have gk : g ≤ k := (Nat.le_of_dvd hd (Nat.gcd_dvd_right x d)).trans dk
  have ny : n ≤ g*(a+b) := by rw [hgc]; exact lo.trans ord.le
  by_cases ht : a+b < T
  · exact ny.trans (Nat.mul_le_mul gk ht.le)
  have hc := abc a b ha hb (Nat.coprime_div_gcd_div_gcd hg) (le_of_not_gt ht)
  have hr := radbound hp hq hu hv hb he hf
    (show a ∣ p^e*u from ⟨g, hga.symm.trans (Nat.mul_comm g a)⟩)
    (show a+b ∣ q^f*v from ⟨g, hgc.symm.trans (Nat.mul_comm g (a+b))⟩)
  have hy : n ≤ (k^3*(u*v))^2 := calc
    n ≤ g*(a+b) := ny
    _ ≤ g^2 * (p*q*(u*v)*b)^2 :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) g) (hc.trans (Nat.pow_le_pow_left hr _))
    _ = (p*q*d*(u*v))^2 := by rw [← hgb]; ring
    _ ≤ (k^3*(u*v))^2 := by
      rw [show k^3 = k*k*k by ring]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul pk qk) dk)) _
  have bad : n^2 < n^2 := calc
    n^2 ≤ ((k^3*(u*v))^2)^2 := Nat.pow_le_pow_left hy 2
    _ = k^12*(u*v)^4 := by ring
    _ < n*n := Nat.mul_lt_mul_of_lt_of_lt hk huv
    _ = n^2 := by ring
  exact (lt_irrefl _ bad).elim

def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) ≤ a+b →
    a+b ≤ ((a*b*(a+b)).primeFactors.prod id)^2

def H2 : Prop :=
  ∀ n k : ℕ,
    n ≤ k * 3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) →
    2 ^ 38 ≤ k → k ^ 12 < n → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    ¬ ∃ p₁ p₂ e₁ e₂ B₁ B₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≤ k ∧ p₂ ≤ k ∧
      1 ≤ e₁ ∧ 1 ≤ e₂ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ ¬ p₁ ∣ B₁ ∧ ¬ p₂ ∣ B₂ ∧
      B₁ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      B₂ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      (B₁ * B₂) ^ 4 < n ∧
      n ≤ p₁ ^ e₁ * B₁ ∧ p₁ ^ e₁ * B₁ < n + k ∧
      n ≤ p₂ ^ e₂ * B₂ ∧ p₂ ^ e₂ * B₂ < n + k ∧
      p₁ ^ e₁ * B₁ ≠ p₂ ^ e₂ * B₂

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1.H1 := by
  intro h hfin n k h0 hk hlog ex
  refine hfin n k ?_ h0 hk hlog ex
  obtain ⟨p,q,e,f,u,v,hp,hq,_,pk,qk,he,hf,hu,hv,_,_,_,_,huv,lo,hi,lo',hi',hne⟩ := ex
  rcases lt_or_gt_of_ne hne with hor | hor
  · exact ordered h hp.pos hq.pos hu hv he hf pk qk hk huv lo hi' hor
  · rw [mul_comm] at huv
    exact ordered h hq.pos hp.pos hv hu hf he qk pk hk huv lo' hi hor

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2
