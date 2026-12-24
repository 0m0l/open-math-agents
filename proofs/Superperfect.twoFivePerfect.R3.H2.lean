import OMAReductions.R_Superperfect_twoFivePerfect_R3
import Mathlib
/-!
We strengthen the criterion for OEIS A272930 by Codex 4e1cd5b1 to preserve
the exact witness n. The factors x/d and y/e recover the odd prime factors
of multiplicity one in n and its divisor sum, respectively.
-/
namespace Sigma106

open Finset ArithmeticFunction
def G (n : ℕ) := (n.primeFactorsList.map fun p => if p = 2 then 1 else p + 1).prod

theorem Gpos (n : ℕ) : 0 < G n := by
  unfold G
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons]
    refine mul_pos ?_ ih
    split <;> omega

@[simp] theorem Gone : G 1 = 1 := by simp [G]

theorem Gmul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : G (n*m) = G n * G m := by
  unfold G
  rw [← List.prod_append,← List.map_append]
  exact ((Nat.perm_primeFactorsList_mul hn.ne' hm.ne').map _).prod_eq

theorem Gprime {p : ℕ} (hp : p.Prime) : G p = if p=2 then 1 else p+1 := by
  simp [G,Nat.primeFactorsList_prime hp]

theorem itpos (j n : ℕ) (hn : 0 < n) : 0 < G^[j] n := by
  induction j with
  | zero => exact hn
  | succ k _ => rw [Function.iterate_succ_apply']; exact Gpos _

theorem itmul (j : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    G^[j] (n*m) = G^[j] n * G^[j] m := by
  induction j with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',ih,Gmul (itpos k n hn) (itpos k m hm)]

theorem kill (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : n ≤ k) : G^[k] n = 1 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact Function.iterate_fixed Gone k
    by_cases hpr : n.Prime
    · cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply,Gprime hpr]
        split_ifs with he
        · exact Function.iterate_fixed Gone k
        have hn3 : 3 ≤ n := by omega
        have hodd := hpr.eq_two_or_odd.resolve_left he
        let d := n / 2
        have hd : n = d*2+1 := by dsimp [d]; omega
        rw [show n + 1 = 2*(d+1) by omega,itmul _ (by decide : 0 < 2) (by omega)]
        rw [ih 2 hn3 (by decide) k (by omega),ih (d+1) (by omega) (by omega) k (by omega)]
    · obtain ⟨d,hd,h2,hl⟩ := (Nat.not_prime_iff_exists_dvd_lt (show 2 ≤ n by omega)).mp hpr
      obtain ⟨a,ha⟩ := hd
      have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hh => by simp [hh] at ha; omega)
      have ha1 : a < n := by nlinarith
      rw [ha,itmul _ (by omega : 0 < d) ha0,ih d hl (by omega) k (by omega),
        ih a ha1 ha0 k (by omega),one_mul]

def partialG (r n : ℕ) := ∏ j ∈ range r, G^[2*j] n
def F (n : ℕ) := partialG n n
def L (n : ℕ) := G (F n)

theorem Fpos {n : ℕ} (hn : 0 < n) : 0 < F n := by
  unfold F partialG
  exact Finset.prod_pos fun j _ => itpos (2*j) _ hn

theorem Fstable {r n : ℕ} (hn : 0 < n) (h : n ≤ r) : F n = partialG r n := by
  unfold F partialG
  exact prod_subset (range_mono h) fun j _ hj => kill _ hn _ (by simp at hj;omega)

theorem Fmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : F (a*b) = F a * F b := by
  rw [Fstable ha (show a ≤ a*b from Nat.le_mul_of_pos_right _ hb),
    Fstable hb (show b ≤ a*b from Nat.le_mul_of_pos_left _ ha)]
  unfold F partialG
  simp only [itmul _ ha hb,prod_mul_distrib]

lemma Gprod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i, 0 < f i) :
    G (∏ i ∈ s, f i) = ∏ i ∈ s, G (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,Gmul (h a) (prod_pos (fun _ _ => h _)),ih]

theorem commute {n : ℕ} (hn : 0 < n) : F (G n) = L n := by
  unfold L
  rw [Fstable (Gpos n) (show G n ≤ n+G n by omega),Fstable hn (show n ≤ n+G n by omega)]
  unfold partialG
  rw [Gprod _ _ (fun j => itpos (2*j) n hn)]
  exact prod_congr rfl fun j _ => (Function.iterate_succ_apply G (2*j) n).symm.trans
    (Function.iterate_succ_apply' G (2*j) n)

theorem balance {n : ℕ} (hn : 0 < n) : F n = n * G (L n) := by
  rw [Fstable hn (show n ≤ n+1 by omega)]
  unfold L F partialG
  rw [prod_range_succ',Gprod _ _ (fun i => itpos (2*i) n hn),
    Gprod _ _ (fun i => Gpos (G^[2*i] n))]
  simp only [Nat.mul_zero,Function.iterate_zero_apply]
  rw [mul_comm n]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [show 2*(i+1) = (2*i+1)+1 by omega,Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem Geq {u : ℕ} (hu : Squarefree u) (ho : Odd u) : G u = sigma 1 u := by
  have hm := isMultiplicative_sigma (k:=1)
  have he (p : ℕ) (hp : p ∈ u.primeFactors) : G p = sigma 1 p := by
    have hh := Nat.prime_of_mem_primeFactors hp
    have hn : p ≠ 2 := by
      intro h
      subst p
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    rw [Gprime hh,if_neg hn]
    simpa [sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hh).symm
  have hp := fun p (h : p ∈ u.primeFactors) => (Nat.prime_of_mem_primeFactors h).pos
  have hprod (s : Finset ℕ) (hs : s ⊆ u.primeFactors) :
      G (∏ p ∈ s, p) = ∏ p ∈ s, sigma 1 p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hn ih =>
      rw [insert_subset_iff] at hs
      rw [prod_insert hn,prod_insert hn,Gmul (hp p hs.1) (prod_pos (fun _ h => hp _ (hs.2 h))),
        he _ hs.1, ih hs.2]
  simpa only [Nat.prod_primeFactors_of_squarefree hu, hm.prod_primeFactors hu] using
    hprod _ (Subset.rfl : u.primeFactors ⊆ _)

def DensePart (a : ℕ) := ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a → p^2 ∣ a

theorem decompose (n : ℕ) (hn : 0 < n) :
    ∃ a u : ℕ, n = a*u ∧ 0 < a ∧ DensePart a ∧ a.Coprime u ∧ Odd u ∧ Squarefree u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : DensePart n
    · exact ⟨n,1,mul_one n |>.symm,hn,h,by simp,odd_one,squarefree_one⟩
    unfold DensePart at h
    push Not at h
    obtain ⟨p,hp,hn2,hpn,hnd⟩ := h
    obtain ⟨r,rfl⟩ := hpn
    have hr : 0 < r := Nat.pos_of_ne_zero (fun he => by simp [he] at hn)
    have hlt : r < p*r := by nlinarith [hp.one_lt]
    obtain ⟨a,u,rfl,ha,hd,hau,hou,hs⟩ := ih r hlt hr
    have hpu : p.Coprime (a*u) := hp.coprime_iff_not_dvd.mpr fun h => hnd
      (by rw [sq];exact Nat.mul_dvd_mul_left p h)
    obtain ⟨hpa,hpu⟩ := Nat.coprime_mul_iff_right.mp hpu
    refine ⟨a,p*u,by ring,ha,hd,Nat.coprime_mul_iff_right.mpr ⟨hpa.symm,hau⟩,?_,?_⟩
    · exact (hp.odd_of_ne_two hn2).mul hou
    exact (Nat.squarefree_mul hpu).mpr ⟨hp.squarefree,hs⟩

theorem Lmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a * L b := by
  unfold L
  rw [Fmul ha hb,Gmul (Fpos ha) (Fpos hb)]

theorem Lpos (n : ℕ) : 0 < L n := Gpos _

lemma to_test {S T X Y u v : ℕ}
    (hs : 0 < S) (ht : 0 < T) (hx : 0 < X) (hy : 0 < Y) (hu : 0 < u) (hv : 0 < v)
    (h1 : S * G v = X * u) (h2 : T * G u = Y * v) :
    F S * L T = u * F X * L Y := by
  have he := congrArg F h1
  rw [Fmul hs (Gpos v),Fmul hx hu,commute hv] at he
  have hf := congrArg L h2
  rw [Lmul ht (Gpos u),Lmul hy hv,show L (G u) = G (L u) from congrArg G (commute hu)] at hf
  apply mul_right_cancel₀ (Gpos (L u)).ne'
  calc
    _ = F S * (L T * G (L u)) := by ring
    _ = F S * (L Y * L v) := by rw [hf]
    _ = (F S * L v) * L Y := by ring
    _ = (F X * (u * G (L u))) * L Y := by rw [he,← balance hu]
    _ = _ := by ring

lemma from_test {S T X Y u v : ℕ}
    (hs : 0 < S) (ht : 0 < T) (hx : 0 < X) (hy : 0 < Y) (hv : 0 < v)
    (h1 : F S * L T = u * F X * L Y) (h2 : F T * L S = v * F Y * L X) :
    S * G v = X * u := by
  have hf := congrArg G h2
  rw [Gmul (Fpos ht) (Lpos S),
    Gmul (mul_pos hv (Fpos hy)) (Lpos X),Gmul hv (Fpos hy)] at hf
  change L T * G (L S) = G v * L Y * G (L X) at hf
  apply mul_right_cancel₀ (mul_pos (Lpos Y) (Gpos (L X))).ne'
  calc
    _ = S * (G v * L Y * G (L X)) := by ring
    _ = S * (L T * G (L S)) := by rw [hf]
    _ = (S * G (L S)) * L T := by ring
    _ = u * F X * L Y := by rw [← balance hs,h1]
    _ = _ := by rw [balance hx]; ring

def Test (m n : ℕ) : Prop :=
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ DensePart A ∧ DensePart B ∧
    let x := F (sigma 1 B) * L (sigma 1 A)
    let y := F (sigma 1 A) * L (sigma 1 B)
    let d := F (m*A) * L B
    let e := F B * L (m*A)
    d ∣ x ∧ e ∣ y ∧
      A.Coprime (x/d) ∧ Odd (x/d) ∧ Squarefree (x/d) ∧
      B.Coprime (y/e) ∧ Odd (y/e) ∧ Squarefree (y/e) ∧ n = A * (x/d)

lemma sigma_parts {n a u : ℕ} (h : n = a*u)
    (hc : a.Coprime u) (ho : Odd u) (hs : Squarefree u) :
    sigma 1 n = sigma 1 a * G u := by
  rw [h,isMultiplicative_sigma.map_mul_of_coprime hc,Geq hs ho]

theorem criterion (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (0 < n ∧ sigma 1 (sigma 1 n) = m*n) ↔ Test m n := by
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨A,u,he,ha,ha',hcu,hou,hsu⟩ := decompose n hn
    obtain ⟨B,v,hf,hb,hb',hcv,hov,hsv⟩ := decompose (sigma 1 n) (sigma_pos_iff.mpr hn)
    have h1 : sigma 1 B * G v = m*A*u := by
      rw [← sigma_parts hf hcv hov hsv,h,he,mul_assoc]
    have h2 : sigma 1 A * G u = B*v := (sigma_parts he hcu hou hsu).symm.trans hf
    have hu := Nat.pos_of_ne_zero hsu.ne_zero
    have hv := Nat.pos_of_ne_zero hsv.ne_zero
    have hmA := mul_pos hm ha
    have hsa := (sigma_pos_iff (k:=1)).mpr ha
    have hsb := (sigma_pos_iff (k:=1)).mpr hb
    have hx := to_test hsb hsa hmA hb hu hv h1 h2
    have hy := to_test hsa hsb hb hmA hv hu h2 h1
    rw [mul_assoc u] at hx
    rw [mul_assoc v] at hy
    refine ⟨A,B,ha,hb,ha',hb',?_⟩
    dsimp only
    rw [hx,hy, Nat.mul_div_cancel _ (mul_pos (Fpos hmA) (Lpos B)),
      Nat.mul_div_cancel _ (mul_pos (Fpos hb) (Lpos (m*A)))]
    exact ⟨dvd_mul_left _ _,dvd_mul_left _ _,hcu,hou,hsu,hcv,hov,hsv,he⟩
  · rintro ⟨A,B,ha,hb,_,_,htest⟩
    let x := F (sigma 1 B) * L (sigma 1 A)
    let y := F (sigma 1 A) * L (sigma 1 B)
    let d := F (m*A) * L B
    let e := F B * L (m*A)
    let u := x / d
    let v := y / e
    change d ∣ x ∧ e ∣ y ∧ A.Coprime u ∧ Odd u ∧ Squarefree u ∧
      B.Coprime v ∧ Odd v ∧ Squarefree v ∧ n = A*u at htest
    obtain ⟨hd,he,hcu,hou,hsu,hcv,hov,hsv,hn⟩ := htest
    have hu := Nat.pos_of_ne_zero hsu.ne_zero
    have hv := Nat.pos_of_ne_zero hsv.ne_zero
    have hmA := mul_pos hm ha
    have hsa := (sigma_pos_iff (k:=1)).mpr ha
    have hsb := (sigma_pos_iff (k:=1)).mpr hb
    have hx : F (sigma 1 B) * L (sigma 1 A) = u * F (m*A) * L B := by
      rw [mul_assoc u]
      exact (Nat.div_mul_cancel hd).symm
    have hy : F (sigma 1 A) * L (sigma 1 B) = v * F B * L (m*A) := by
      rw [mul_assoc v]
      exact (Nat.div_mul_cancel he).symm
    have h1 := from_test hsb hsa hmA hb hv hx hy
    have h2 := from_test hsa hsb hb hmA hu hy hx
    rw [hn]
    refine ⟨mul_pos ha hu,?_⟩
    rw [sigma_parts rfl hcu hou hsu,h2,sigma_parts rfl hcv hov hsv,h1,mul_assoc]

end Sigma106

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R3.H2 := Sigma106.criterion
