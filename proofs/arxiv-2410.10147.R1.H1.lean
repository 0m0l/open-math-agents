import OMAReductions.R_arxiv_2410_10147_R1

section
open OMA.S_arxiv_2410_10147
open scoped BigOperators
open private avg fhat chi bit bit_not fourier_expansion fhat_linear_comb
  avg_mul_eq_sum_fhat fhat_T T from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability

def antipode {n : ℕ} (x : Cube n) : Cube n := fun i => !(x i)

noncomputable def component {n : ℕ} (evenPart : Bool) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  (g x + (if evenPart then 1 else -1) * g (antipode x)) / 2

private theorem chi_antipode {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S (antipode x) = (-1 : ℝ)^S.card * chi S x := by
  classical
  unfold chi
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      pow_succ, ih]
    simp only [antipode, bit_not]
    ring

theorem fhat_component {n : ℕ} (evenPart : Bool) (g : Cube n → ℝ)
    (S : Finset (Fin n)) :
    fhat (component evenPart g) S =
      if decide (Even S.card) = evenPart then fhat g S else 0 := by
  classical
  let a : Finset (Fin n) → ℝ := fun V =>
    (1 + (if evenPart then 1 else -1) * (-1 : ℝ)^V.card) / 2 * fhat g V
  have hex : component evenPart g = fun x => ∑ V, a V * chi V x := by
    funext x
    unfold component
    rw [fourier_expansion g x, fourier_expansion g (antipode x), Finset.mul_sum]
    simp_rw [chi_antipode]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun V _ => ?_
    dsimp [a]
    ring
  rw [hex, fhat_linear_comb]
  rcases Nat.even_or_odd S.card with he | ho
  · simp [a, he, he.neg_one_pow]
    cases evenPart <;> simp
  · have hn : ¬ Even S.card := by
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := ho
      omega
    simp [a, hn, Odd.neg_one_pow ho]
    cases evenPart <;> simp

theorem avg_component_mul {n : ℕ} (evenPart : Bool) (g h : Cube n → ℝ) :
    avg (fun x => component evenPart g x * component evenPart h x) =
      ∑ S, if decide (Even S.card) = evenPart then fhat g S * fhat h S else 0 := by
  rw [avg_mul_eq_sum_fhat]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [fhat_component]
  split <;> simp_all

theorem avg_component_noise_sq {n : ℕ} (evenPart : Bool) (r : ℝ) (g : Cube n → ℝ) :
    avg (fun x => (component evenPart (T r g) x)^2) =
      ∑ S, if decide (Even S.card) = evenPart then
            (r^S.card)^2 * (fhat g S)^2 else 0 := by
  simp only [sq, avg_component_mul, fhat_T]
  refine Finset.sum_congr rfl fun S _ => ?_
  split <;> ring

theorem avg_component_source_noise {n : ℕ} (evenPart : Bool) (r : ℝ) (g : Cube n → ℝ) :
    avg (fun x => component evenPart g x * component evenPart (T r g) x) =
      ∑ S, if decide (Even S.card) = evenPart then r^S.card * (fhat g S)^2 else 0 := by
  simp only [avg_component_mul, fhat_T]
  refine Finset.sum_congr rfl fun S _ => ?_
  split <;> ring

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open scoped BigOperators
open private avg avg_const avg_const_mul avg_add avg_sub avg_mono avg_succ linFunc bit fhat
  avg_mul_eq_sum_fhat parseval fhat_linFunc_eq_fhat
  from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability

noncomputable def powerSum {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i, (a i)^k
noncomputable def moment {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  avg (fun x => (linFunc a x)^k)

private theorem powerSum_succ {n : ℕ} (a : Fin (n+1) → ℝ) (k : ℕ) :
    powerSum a k = (a 0)^k + powerSum (fun i => a i.succ) k := by
  unfold powerSum
  rw [Fin.sum_univ_succ]

private theorem moment_succ {n : ℕ} (a : Fin (n+1) → ℝ) (k : ℕ) :
    moment a k = avg (fun x =>
      (((a 0) + linFunc (fun i => a i.succ) x)^k +
        (-(a 0) + linFunc (fun i => a i.succ) x)^k)/2) := by
  have hc : ∀ (b : Bool) (x : Cube n), linFunc a (Fin.cons b x) =
      a 0 * bit b + linFunc (fun i => a i.succ) x := by
    intro b x
    unfold linFunc
    rw [Fin.sum_univ_succ]
    simp
  unfold moment
  rw [avg_succ]
  simp_rw [hc]
  simp only [bit, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
  unfold avg
  rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]

private theorem moment_succ_2 {n : ℕ} (a : Fin (n+1) → ℝ) :
    moment a 2 = (a 0)^2 + moment (fun i => a i.succ) 2 := by
  rw [moment_succ]
  calc
    _ = avg (fun x => (a 0)^2 + (linFunc (fun i => a i.succ) x)^2) := by
      congr 1; funext x; ring
    _ = _ := by simp only [moment, avg_add, avg_const]

private theorem moment_succ_4 {n : ℕ} (a : Fin (n+1) → ℝ) :
    moment a 4 = (a 0)^4 + (6*(a 0)^2)*moment (fun i => a i.succ) 2 + moment (fun i => a i.succ) 4 := by
  rw [moment_succ]
  calc
    _ = avg (fun x => (a 0)^4 + (6*(a 0)^2)*(linFunc (fun i => a i.succ) x)^2 + (linFunc (fun i => a i.succ) x)^4) := by
      congr 1; funext x; ring
    _ = _ := by simp only [moment, avg_add, avg_const_mul, avg_const]

private theorem moment_succ_6 {n : ℕ} (a : Fin (n+1) → ℝ) :
    moment a 6 = (a 0)^6 + (15*(a 0)^4)*moment (fun i => a i.succ) 2 + (15*(a 0)^2)*moment (fun i => a i.succ) 4 + moment (fun i => a i.succ) 6 := by
  rw [moment_succ]
  calc
    _ = avg (fun x => (a 0)^6 + (15*(a 0)^4)*(linFunc (fun i => a i.succ) x)^2 + (15*(a 0)^2)*(linFunc (fun i => a i.succ) x)^4 + (linFunc (fun i => a i.succ) x)^6) := by
      congr 1; funext x; ring
    _ = _ := by simp only [moment, avg_add, avg_const_mul, avg_const]

private theorem moment_succ_8 {n : ℕ} (a : Fin (n+1) → ℝ) :
    moment a 8 = (a 0)^8 + (28*(a 0)^6)*moment (fun i => a i.succ) 2 + (70*(a 0)^4)*moment (fun i => a i.succ) 4 + (28*(a 0)^2)*moment (fun i => a i.succ) 6 + moment (fun i => a i.succ) 8 := by
  rw [moment_succ]
  calc
    _ = avg (fun x => (a 0)^8 + (28*(a 0)^6)*(linFunc (fun i => a i.succ) x)^2 + (70*(a 0)^4)*(linFunc (fun i => a i.succ) x)^4 + (28*(a 0)^2)*(linFunc (fun i => a i.succ) x)^6 + (linFunc (fun i => a i.succ) x)^8) := by
      congr 1; funext x; ring
    _ = _ := by simp only [moment, avg_add, avg_const_mul, avg_const]

private theorem moment_succ_10 {n : ℕ} (a : Fin (n+1) → ℝ) :
    moment a 10 = (a 0)^10 + (45*(a 0)^8)*moment (fun i => a i.succ) 2 + (210*(a 0)^6)*moment (fun i => a i.succ) 4 + (210*(a 0)^4)*moment (fun i => a i.succ) 6 + (45*(a 0)^2)*moment (fun i => a i.succ) 8 + moment (fun i => a i.succ) 10 := by
  rw [moment_succ]
  calc
    _ = avg (fun x => (a 0)^10 + (45*(a 0)^8)*(linFunc (fun i => a i.succ) x)^2 + (210*(a 0)^6)*(linFunc (fun i => a i.succ) x)^4 + (210*(a 0)^4)*(linFunc (fun i => a i.succ) x)^6 + (45*(a 0)^2)*(linFunc (fun i => a i.succ) x)^8 + (linFunc (fun i => a i.succ) x)^10) := by
      congr 1; funext x; ring
    _ = _ := by simp only [moment, avg_add, avg_const_mul, avg_const]

theorem rademacher_moments {n : ℕ} (a : Fin n → ℝ) :
    moment a 2 = (powerSum a 2) ∧
    moment a 4 = 3*(powerSum a 2)^2-2*(powerSum a 4) ∧
    moment a 6 = 15*(powerSum a 2)^3-30*(powerSum a 2)*(powerSum a 4)+16*(powerSum a 6) ∧
    moment a 8 = 105*(powerSum a 2)^4-420*(powerSum a 2)^2*(powerSum a 4)+140*(powerSum a 4)^2+448*(powerSum a 2)*(powerSum a 6)-272*(powerSum a 8) ∧
    moment a 10 = 945*(powerSum a 2)^5-6300*(powerSum a 2)^3*(powerSum a 4)+6300*(powerSum a 2)*(powerSum a 4)^2+10080*(powerSum a 2)^2*(powerSum a 6)-6720*(powerSum a 4)*(powerSum a 6)-12240*(powerSum a 2)*(powerSum a 8)+7936*(powerSum a 10) := by
  induction n with
  | zero =>
    have hz : ∀ x : Cube 0, linFunc a x = 0 := by intro x; simp [linFunc]
    norm_num [moment, hz, avg_const, powerSum]
  | succ n ih =>
    obtain ⟨h2,h4,h6,h8,h10⟩ := ih (fun i => a i.succ)
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp only [moment_succ_2, moment_succ_4, moment_succ_6, moment_succ_8, moment_succ_10, powerSum_succ,
        h2,h4,h6,h8,h10] <;> ring


private noncomputable def poly (u : ℝ) : ℝ := (141075/524288)*u^0 + (211393/204800)*u^1 + ((-72607/216000))*u^2 + (9833/140625)*u^3 + ((-4768/703125))*u^4 + (63488/263671875)*u^5

private noncomputable def ep (x y z v : ℝ) : ℝ := 503840768*v/263671875 + 1995392*x^2/3515625 - 28442624*x*y/17578125 - 31817557*x/337500000 + 2976112*y/5859375 - 19383808*z/17578125 + 7900084478647/9216000000000

private theorem abs_le_poly (a : ℝ) : |a| ≤ poly (a^2) := by
  let u := |a| / (5/8)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hh : poly (a^2) - |a| = (5/8)/8847360 *
      (u-1)^2*(u-3)^2*(u-5)^2*(31*u^4+558*u^3+3872*u^2+12594*u+16929) := by
    rw [← sq_abs a]
    unfold poly u
    ring
  rw [← sub_nonneg, hh]
  positivity

private theorem ep_unit {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ep ((41/100*s)*t) ((41/100*s)^2*t) ((41/100*s)^3*t) ((41/100)*(41/100*s)^3*t) ≤ 877/1000 := by
  rw [← sub_nonneg]
  by_cases h0 : s ≤ 1/2
  · have hpos0 : 0 ≤ (t-(0)) := by linarith
    have hpos1 : 0 ≤ ((1)-t) := by linarith
    have hpos2 : 0 ≤ (s-(0)) := by linarith
    have hpos3 : 0 ≤ ((1/2)-s) := by linarith
    calc
      0 ≤ (182347521353/1152000000000)*((1)-t)^2*((1/2)-s)^3 +
          (182347521353/384000000000)*((1)-t)^2*(s-(0))^1*((1/2)-s)^2 +
          (182347521353/384000000000)*((1)-t)^2*(s-(0))^2*((1/2)-s)^1 +
          (182347521353/1152000000000)*((1)-t)^2*(s-(0))^3 +
          (182347521353/576000000000)*(t-(0))^1*((1)-t)^1*((1/2)-s)^3 +
          (9541466773973/8640000000000)*(t-(0))^1*((1)-t)^1*(s-(0))^1*((1/2)-s)^2 +
          (1175237034639617/1080000000000000)*(t-(0))^1*((1)-t)^1*(s-(0))^2*((1/2)-s)^1 +
          (1088187557547261031/3375000000000000000)*(t-(0))^1*((1)-t)^1*(s-(0))^3 +
          (182347521353/1152000000000)*(t-(0))^2*((1/2)-s)^3 +
          (10877295087061/17280000000000)*(t-(0))^2*(s-(0))^1*((1/2)-s)^2 +
          (912598536046849/2160000000000000)*(t-(0))^2*(s-(0))^2*((1/2)-s)^1 +
          (572652019661123687/6750000000000000000)*(t-(0))^2*(s-(0))^3 := by positivity
      _ = _ := by unfold ep; ring
  · by_cases h1 : t ≤ 1/2
    · have hpos0 : 0 ≤ (t-(0)) := by linarith
      have hpos1 : 0 ≤ ((1/2)-t) := by linarith
      have hpos2 : 0 ≤ (s-(1/2)) := by linarith
      have hpos3 : 0 ≤ ((1)-s) := by linarith
      calc
        0 ≤ (182347521353/288000000000)*((1/2)-t)^2*((1)-s)^3 +
            (182347521353/96000000000)*((1/2)-t)^2*(s-(1/2))^1*((1)-s)^2 +
            (182347521353/96000000000)*((1/2)-t)^2*(s-(1/2))^2*((1)-s)^1 +
            (182347521353/288000000000)*((1/2)-t)^2*(s-(1/2))^3 +
            (1078315032737497703/843750000000000000)*(t-(0))^1*((1/2)-t)^1*((1)-s)^3 +
            (3030918567908983093/843750000000000000)*(t-(0))^1*((1/2)-t)^1*(s-(1/2))^1*((1)-s)^2 +
            (2650125369969163061/843750000000000000)*(t-(0))^1*((1/2)-t)^1*(s-(1/2))^2*((1)-s)^1 +
            (734654222274640999/843750000000000000)*(t-(0))^1*((1/2)-t)^1*(s-(1/2))^3 +
            (954367410670845031/1687500000000000000)*(t-(0))^2*((1)-s)^3 +
            (2375597110168267061/1687500000000000000)*(t-(0))^2*(s-(1/2))^1*((1)-s)^2 +
            (1777114971206130997/1687500000000000000)*(t-(0))^2*(s-(1/2))^2*((1)-s)^1 +
            (618338279178219623/1687500000000000000)*(t-(0))^2*(s-(1/2))^3 := by positivity
        _ = _ := by unfold ep; ring
    · by_cases h2 : s ≤ 3/4
      · have hpos0 : 0 ≤ (t-(1/2)) := by linarith
        have hpos1 : 0 ≤ ((1)-t) := by linarith
        have hpos2 : 0 ≤ (s-(1/2)) := by linarith
        have hpos3 : 0 ≤ ((3/4)-s) := by linarith
        calc
          0 ≤ (954367410670845031/210937500000000000)*((1)-t)^2*((3/4)-s)^3 +
              (2619349671090401077/210937500000000000)*((1)-t)^2*(s-(1/2))^1*((3/4)-s)^2 +
              (2347852855888800053/210937500000000000)*((1)-t)^2*(s-(1/2))^2*((3/4)-s)^1 +
              (238559073800977613/70312500000000000)*((1)-t)^2*(s-(1/2))^3 +
              (276806596201397453/35156250000000000)*(t-(1/2))^1*((1)-t)^1*((3/4)-s)^3 +
              (77991389226669039/3906250000000000)*(t-(1/2))^1*((1)-t)^1*(s-(1/2))^1*((3/4)-s)^2 +
              (569659603592564839/35156250000000000)*(t-(1/2))^1*((1)-t)^1*(s-(1/2))^2*((3/4)-s)^1 +
              (164867597898193357/35156250000000000)*(t-(1/2))^1*((1)-t)^1*(s-(1/2))^3 +
              (572652019661123687/210937500000000000)*(t-(1/2))^2*((3/4)-s)^3 +
              (1150998875901855029/210937500000000000)*(t-(1/2))^2*(s-(1/2))^1*((3/4)-s)^2 +
              (649831343338780981/210937500000000000)*(t-(1/2))^2*(s-(1/2))^2*((3/4)-s)^1 +
              (20460533010480367/23437500000000000)*(t-(1/2))^2*(s-(1/2))^3 := by positivity
          _ = _ := by unfold ep; ring
      · have hpos0 : 0 ≤ (t-(1/2)) := by linarith
        have hpos1 : 0 ≤ ((1)-t) := by linarith
        have hpos2 : 0 ≤ (s-(3/4)) := by linarith
        have hpos3 : 0 ≤ ((1)-s) := by linarith
        calc
          0 ≤ (238559073800977613/70312500000000000)*((1)-t)^2*((1)-s)^3 +
              (1946210472528796981/210937500000000000)*((1)-t)^2*(s-(3/4))^1*((1)-s)^2 +
              (1816064904370394933/210937500000000000)*((1)-t)^2*(s-(3/4))^2*((1)-s)^1 +
              (618338279178219623/210937500000000000)*((1)-t)^2*(s-(3/4))^3 +
              (164867597898193357/35156250000000000)*(t-(1/2))^1*((1)-t)^1*((1)-s)^3 +
              (419545983796595303/35156250000000000)*(t-(1/2))^1*((1)-t)^1*(s-(3/4))^1*((1)-s)^2 +
              (401695263448082279/35156250000000000)*(t-(1/2))^1*((1)-t)^1*(s-(3/4))^2*((1)-s)^1 +
              (167340778693932749/35156250000000000)*(t-(1/2))^1*((1)-t)^1*(s-(3/4))^3 +
              (20460533010480367/23437500000000000)*(t-(1/2))^2*((1)-s)^3 +
              (455037439227158837/210937500000000000)*(t-(1/2))^2*(s-(3/4))^1*((1)-s)^2 +
              (761411067678610741/210937500000000000)*(t-(1/2))^2*(s-(3/4))^2*((1)-s)^1 +
              (603178735542048871/210937500000000000)*(t-(1/2))^2*(s-(3/4))^3 := by positivity
          _ = _ := by unfold ep; ring

private theorem ep_bound {x y z v : ℝ} (hx : 0<x) (hxy : x^2 ≤ y)
    (hyx : y ≤ 41/100*x) (hyz : y^2 ≤ x*z) (hv : v ≤ 41/100*z) :
    ep x y z v ≤ 877/1000 := by
  let k := y/x
  have hkx : x ≤ k := by apply (le_div_iff₀ hx).2; nlinarith
  have hk : 0 < k := lt_of_lt_of_le hx hkx
  have hkc : k ≤ 41/100 := (div_le_iff₀ hx).2 hyx
  have hky : k*x = y := by dsimp [k]; field_simp
  have hzk : k^2*x ≤ z := by
    apply (le_of_mul_le_mul_right _ hx)
    calc k^2*x*x = (k*x)^2 := by ring
         _ ≤ z*x := by rw [hky]; nlinarith
  have b := ep_unit (t:=x/k) (s:=k/(41/100)) (div_nonneg hx.le hk.le)
    ((div_le_one hk).2 hkx) (div_nonneg hk.le (by norm_num)) ((div_le_one (by norm_num)).2 hkc)
  have hnorm : (41:ℝ)/100*(k/(41/100)) = k := by ring
  rw [hnorm] at b
  have he1 : k*(x/k)=x := by field_simp
  have he2 : k^2*(x/k)=y := by rw [← hky]; field_simp
  have he3 : k^3*(x/k)=k^2*x := by field_simp
  rw [he1,he2,he3] at b
  have he4 : 41/100*k^3*(x/k) = 41/100*(k^2*x) := by field_simp
  rw [he4] at b
  calc ep x y z v ≤ ep x y z (41/100*z) := by unfold ep; linarith only [hv]
       _ ≤ ep x y (k^2*x) (41/100*(k^2*x)) := by unfold ep; linarith only [hzk]
       _ ≤ _ := b


private theorem powerSum_cs {n : ℕ} (a : Fin n → ℝ) (i j : ℕ) :
    (powerSum a (i+j))^2 ≤ powerSum a (i*2)*powerSum a (j*2) := by
  simpa only [powerSum, pow_add, pow_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun k => (a k)^i) (fun k => (a k)^j)

private theorem powerSum_cap {n : ℕ} (a : Fin n → ℝ)
    (hc : ∀ i, (a i)^2 ≤ 41/100) (k : ℕ) :
    powerSum a ((k+1)*2) ≤ 41/100 * powerSum a (k*2) := by
  unfold powerSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc (a i)^((k+1)*2) = (a i)^2 * ((a i)^k)^2 := by rw [pow_mul, pow_succ]; ring
       _ ≤ (41/100) * ((a i)^k)^2 := mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
       _ = _ := by rw [pow_mul]

theorem normalized_abs_moment {n : ℕ} (a : Fin n → ℝ) (ha : powerSum a 2=1)
    (hc : ∀ i, (a i)^2 ≤ 41/100) : avg (fun x => |linFunc a x|) ≤ 877/1000 := by
  have hx : 0 < powerSum a 4 := by
    have hnn : 0 ≤ powerSum a 4 := Finset.sum_nonneg fun i _ => by positivity
    by_contra! h
    have hz := le_antisymm h hnn
    have hcs := powerSum_cs a 0 2
    change (powerSum a 2)^2 ≤ powerSum a 0 * powerSum a 4 at hcs
    rw [ha,hz] at hcs
    norm_num at hcs
  have hxy := powerSum_cs a 1 3
  change (powerSum a 4)^2 ≤ powerSum a 2 * powerSum a 6 at hxy
  rw [ha,one_mul] at hxy
  have hyz := powerSum_cs a 2 4
  have hmono := avg_mono (fun x => abs_le_poly (linFunc a x))
  refine hmono.trans ?_
  have hfun : (fun x => poly ((linFunc a x)^2)) = (fun x => (141075/524288 : ℝ) + (211393/204800)*(linFunc a x)^2 + (-72607/216000)*(linFunc a x)^4 + (9833/140625)*(linFunc a x)^6 + (-4768/703125)*(linFunc a x)^8 + (63488/263671875)*(linFunc a x)^10) := by
    funext x; unfold poly; ring
  calc avg (fun x => poly ((linFunc a x)^2)) = (141075/524288 : ℝ) + (211393/204800)*moment a 2 + (-72607/216000)*moment a 4 + (9833/140625)*moment a 6 + (-4768/703125)*moment a 8 + (63488/263671875)*moment a 10 := by
         rw [hfun]
         simp only [moment, avg_add, avg_const_mul, avg_const]
       _ = ep (powerSum a 4) (powerSum a 6) (powerSum a 8) (powerSum a 10) := by
         obtain ⟨h2,h4,h6,h8,h10⟩ := rademacher_moments a
         rw [h2,h4,h6,h8,h10,ha]
         unfold ep
         ring
       _ ≤ _ := ep_bound hx hxy (powerSum_cap a hc 2) hyz (powerSum_cap a hc 4)

private theorem powerSum_scale {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (k : ℕ) :
    powerSum (fun i => c*a i) k=c^k*powerSum a k := by
  simp [powerSum, mul_pow, Finset.mul_sum]

private theorem linFunc_scale {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (x : Cube n) :
    linFunc (fun i => c*a i) x=c*linFunc a x := by
  simp [linFunc, Finset.mul_sum, mul_assoc]

theorem first_level_cutoff {n : ℕ} (g : Cube n → ℝ) (hbool : ∀ x, |g x| ≤ 1)
    (hcoeff : ∀ i : Fin n, |fhat g {i}| ≤ 14/25) :
    powerSum (fun i => fhat g {i}) 2 ≤ 77/100 := by
  let a : Fin n → ℝ := fun i => fhat g {i}
  change powerSum a 2 ≤ 77/100
  by_contra! h
  let W := powerSum a 2
  have hW : 77/100 < W := h
  have hpos : 0<W := by linarith
  let c := 1/Real.sqrt W
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.2 hpos
  have hs2 := Real.sq_sqrt hpos.le
  have hc : 0<c := by dsimp [c]; positivity
  have hcs : c^2=1/W := by dsimp [c]; rw [div_pow, hs2,one_pow]
  have hvar : powerSum (fun i => c*a i) 2=1 := by
    rw [powerSum_scale,hcs]
    change 1/W*W=1
    field_simp
  have hpoint : ∀ i, (c*a i)^2 ≤ 41/100 := by
    intro i
    have hh : |a i| ≤ 14/25 := hcoeff i
    have hb : (a i)^2 ≤ (14/25:ℝ)^2 := by
      have hh' := abs_le.mp hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh'.2) (sub_nonneg.mpr hh'.1)]
    rw [mul_pow,hcs,one_div_mul_eq_div,div_le_iff₀ hpos]
    linarith
  have hupper := normalized_abs_moment (fun i => c*a i) hvar hpoint
  simp_rw [linFunc_scale,abs_mul,abs_of_pos hc] at hupper
  rw [avg_const_mul] at hupper
  have heq : avg (fun x => g x * linFunc a x) = moment a 2 := by
    unfold moment
    rw [avg_mul_eq_sum_fhat,parseval]
    apply Finset.sum_congr rfl
    intro S _
    dsimp [a]
    rw [fhat_linFunc_eq_fhat]
    split <;> ring
  rw [(rademacher_moments a).1] at heq
  have hmono : W ≤ avg (fun x => |linFunc a x|) := by
    dsimp [W]; rw [← heq]
    apply avg_mono
    intro x
    calc g x*linFunc a x ≤ |g x*linFunc a x| := le_abs_self _
         _ = |g x| * |linFunc a x| := abs_mul _ _
         _ ≤ 1 * |linFunc a x| := mul_le_mul_of_nonneg_right (hbool x) (abs_nonneg _)
         _ = _ := one_mul _
  have hroot : Real.sqrt W ≤ 877/1000 := by
    have hh := (mul_le_mul_of_nonneg_left hmono hc.le).trans hupper
    dsimp [c] at hh
    rw [one_div_mul_eq_div, div_le_iff₀ hs] at hh
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (show 0 ≤ 877/1000 + Real.sqrt W by positivity)]

end YuHalfStability
end

section
namespace YuHalfStability

private noncomputable def pairPower (p s x : ℝ) :=
  ((1+x)^p+s*(1-x)^p)/2

private lemma pairPower_deriv {p s x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (pairPower p s) (p*pairPower (p-1) (-s) x) x := by
  have hl := (((hasDerivAt_id x).const_add (1:ℝ)).rpow_const (p:=p)
    (Or.inl (show (1:ℝ)+x ≠ 0 by linarith)))
  have hr := (((hasDerivAt_id x).const_sub (1:ℝ)).rpow_const (p:=p)
    (Or.inl (show (1:ℝ)-x ≠ 0 by linarith)))
  have hd := (hl.add (hr.const_mul s)).div_const 2
  apply hd.congr_deriv
  dsimp [pairPower]; ring

private lemma pairPower_neg_ge {a x : ℝ} (ha : a ≤ 0) (hx : 0 ≤ x) (h1 : x<1) :
    1 ≤ pairPower a 1 x := by
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hp hm)
    (show (1+x)*(1-x) ≤ 1 by nlinarith [sq_nonneg x]) ha
  rw [Real.mul_rpow hp.le hm.le] at h
  have hpn := Real.rpow_pos_of_pos hp a
  have hmn := Real.rpow_pos_of_pos hm a
  unfold pairPower
  nlinarith [sq_nonneg ((1+x)^a-(1-x)^a)]

private theorem from_nonnegative_derivative {f d : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h0 : 0 ≤ f 0) (hd : ∀ x ∈ Set.Icc 0 a, HasDerivAt f (d x) x)
    (hn : ∀ x ∈ Set.Icc 0 a, 0 ≤ d x) : ∀ x ∈ Set.Icc 0 a, 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 a)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))
  intro x hx
  exact h0.trans (hm ⟨le_rfl, ha⟩ hx hx.1)

theorem power_mean_quartic {p t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    ((1+t)^p+(1-t)^p)/2 ≤ 1-p*(1-p)/2*t^2-p*(1-p)*(2-p)*(3-p)/24*t^4 := by
  let B:=p*(1-p)/2
  let C:=p*(1-p)*(2-p)*(3-p)/24
  let c2:=p*(p-1)
  let c3:=c2*(p-2)
  let c4:=c3*(p-3)
  let F0:=fun x : ℝ => 1-B*x^2-C*x^4-pairPower p 1 x
  let F1:=fun x : ℝ => -(2*B)*x-4*C*x^3-p*pairPower (p-1) (-1) x
  let F2:=fun x : ℝ => -(2*B)-12*C*x^2-c2*pairPower (p-2) 1 x
  let F3:=fun x : ℝ => -(24*C)*x-c3*pairPower (p-3) (-1) x
  let F4:=fun x : ℝ => -(24*C)-c4*pairPower (p-4) 1 x
  have d0 : ∀ x ∈ Set.Icc 0 t, HasDerivAt F0 (F1 x) x := by
    intro x hx
    have hpoly := ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul B)).sub (((hasDerivAt_id x).pow 4).const_mul C)
    have hd := hpoly.sub (pairPower_deriv (p:=p) (s:=1) hx.1 (lt_of_le_of_lt hx.2 ht1))
    apply hd.congr_deriv
    dsimp [F0,F1] <;> ring
  have d1 : ∀ x ∈ Set.Icc 0 t, HasDerivAt F1 (F2 x) x := by
    intro x hx
    have hd := ((((hasDerivAt_id x).const_mul (-(2*B))).sub
      (((hasDerivAt_id x).pow 3).const_mul (4*C)))).sub
      ((pairPower_deriv (p:=p-1) (s:=-1) hx.1 (lt_of_le_of_lt hx.2 ht1)).const_mul p)
    apply hd.congr_deriv
    dsimp [F1,F2,c2] <;>
      simp only [show p-1-1=p-2 by ring, neg_neg] <;> ring
  have d2 : ∀ x ∈ Set.Icc 0 t, HasDerivAt F2 (F3 x) x := by
    intro x hx
    have hd := (((hasDerivAt_const x (-(2*B))).sub
      (((hasDerivAt_id x).pow 2).const_mul (12*C)))).sub
      ((pairPower_deriv (p:=p-2) (s:=1) hx.1 (lt_of_le_of_lt hx.2 ht1)).const_mul c2)
    apply hd.congr_deriv
    dsimp [F2,F3,c3] <;>
      simp only [show p-2-1=p-3 by ring] <;> ring
  have d3 : ∀ x ∈ Set.Icc 0 t, HasDerivAt F3 (F4 x) x := by
    intro x hx
    have hd := ((hasDerivAt_id x).const_mul (-(24*C))).sub
      ((pairPower_deriv (p:=p-3) (s:=-1) hx.1 (lt_of_le_of_lt hx.2 ht1)).const_mul c3)
    apply hd.congr_deriv
    dsimp [F3,F4,c4] <;>
      simp only [show p-3-1=p-4 by ring, neg_neg] <;> ring
  have h4 : ∀ x ∈ Set.Icc 0 t, 0 ≤ F4 x := by
    intro x hx
    have h := pairPower_neg_ge (a:=p-4) (by linarith) hx.1 (lt_of_le_of_lt hx.2 ht1)
    have hc : c4 ≤ 0 := by
      dsimp [c4,c3,c2]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)) (by linarith)) (by linarith)
    have hC : c4= -24*C := by dsimp [C,c2,c3,c4]; ring
    dsimp [F4]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr h)]
  have h3 := from_nonnegative_derivative ht (show 0 ≤ F3 0 by simp [F3,pairPower]) d3 h4
  have h2 := from_nonnegative_derivative ht
    (show 0 ≤ F2 0 by simp [F2,pairPower,B,c2]; nlinarith) d2 h3
  have h1 := from_nonnegative_derivative ht (show 0 ≤ F1 0 by simp [F1,pairPower]) d1 h2
  have h0 := from_nonnegative_derivative ht (show 0 ≤ F0 0 by simp [F0,pairPower]) d0 h1 t ⟨ht,le_rfl⟩
  dsimp [F0,pairPower,B,C] at h0
  linarith

theorem power_lower_quadratic {p y : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) :
    1-p*y-p*(1-p)*y^2/(2*(1-y)^2) ≤ (1-y)^p := by
  let M := p*(1-p)/(1-y)^2
  let F0 := fun x : ℝ => (1-x)^p - 1 + p*x + M/2*x^2
  let F1 := fun x : ℝ => -p*(1-x)^(p-1) + p + M*x
  let F2 := fun x : ℝ => p*(p-1)*(1-x)^(p-2) + M
  have d0 : ∀ x ∈ Set.Icc 0 y, HasDerivAt F0 (F1 x) x := by
    intro x hx
    have hpos : 0 < 1-x := by linarith [hx.2]
    have hpw := ((hasDerivAt_id x).const_sub (1:ℝ)).rpow_const (p:=p) (Or.inl hpos.ne')
    have hd := (((hpw.sub_const 1).add ((hasDerivAt_id x).const_mul p))).add
      (((hasDerivAt_id x).pow 2).const_mul (M/2))
    apply hd.congr_deriv
    dsimp [F1]; ring
  have d1 : ∀ x ∈ Set.Icc 0 y, HasDerivAt F1 (F2 x) x := by
    intro x hx
    have hpos : 0 < 1-x := by linarith [hx.2]
    have hpw := ((hasDerivAt_id x).const_sub (1:ℝ)).rpow_const (p:=p-1) (Or.inl hpos.ne')
    have hd := (((hpw.const_mul (-p)).add_const p)).add ((hasDerivAt_id x).const_mul M)
    apply hd.congr_deriv
    dsimp [F2]
    rw [show p-1-1=p-2 by ring]; ring
  have h2 : ∀ x ∈ Set.Icc 0 y, 0 ≤ F2 x := by
    intro x hx
    have hpos : 0 < 1-x := by linarith [hx.2]
    have hypos : 0 < 1-y := by linarith
    have hpow : (1-x)^(p-2)*(1-x)^2=(1-x)^p := by
      rw [← Real.rpow_natCast (1-x) 2, ← Real.rpow_add hpos]
      norm_num
    have hb : (1-x)^(p-2) ≤ 1/(1-y)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hypos)).2
      calc
        _ ≤ (1-x)^(p-2)*(1-x)^2 := mul_le_mul_of_nonneg_left
            (by nlinarith [mul_nonneg (show 0 ≤ y-x by linarith [hx.2]) (show 0 ≤ 2-x-y by linarith [hx.2])])
            (Real.rpow_nonneg hpos.le _)
        _ = _ := hpow
        _ ≤ 1 := Real.rpow_le_one hpos.le (by linarith [hx.1]) hp.le
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ p*(1-p) from mul_nonneg hp.le (by linarith))
    dsimp [F2,M]
    calc 0 ≤ p*(1-p)*(1/(1-y)^2)-p*(1-p)*(1-x)^(p-2) := sub_nonneg.mpr hh
         _ = _ := by ring
  have h1 := from_nonnegative_derivative hy (show 0 ≤ F1 0 by simp [F1]) d1 h2
  have h0 := from_nonnegative_derivative hy (show 0 ≤ F0 0 by simp [F0]) d0 h1 y ⟨hy,le_rfl⟩
  dsimp [F0,M] at h0
  have he : p*(1-p)*y^2/(2*(1-y)^2)=p*(1-p)/(1-y)^2/2*y^2 := by
    rw [div_mul_eq_div_div]; ring
  rw [he]; linarith only [h0]

private theorem lower_with_coeff {p y C : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) (hC : 1 ≤ 2*C*(1-y)^2) :
    1-p*y-C*(p*(1-p)*y^2) ≤ (1-y)^p := by
  have hh : p*(1-p)*y^2/(2*(1-y)^2) ≤ C*(p*(1-p)*y^2) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))).2
    have h := mul_le_mul_of_nonneg_left hC (show 0 ≤ p*(1-p)*y^2 by
      exact mul_nonneg (mul_nonneg hp.le (by linarith)) (sq_nonneg _))
    linarith only [h]
  linarith only [hh,power_lower_quadratic hp hp1 hy hy1]

theorem two_point_half {r t : ℝ} (hr : 0<r) (hr' : r≤1/2) (ht : 0≤t) (ht' : t<1) :
    let p:=1-r^2/2
    ((1+t)^p+(1-t)^p)/2 ≤ ((1+Real.sqrt (1-r^2*t^2))/2)^p := by
  intro p
  let z:=r^2*t^2
  have hrr : r^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤1/2+r by linarith)]
  have htt : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (show 0≤1+t by linarith)]
  have hz : 0≤z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz1 : z≤1/4 := le_trans (by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left htt (sq_nonneg r)]) hrr
  have hp : 0<p := by dsimp [p]; linarith
  have hp1 : p<1 := by dsimp [p]; nlinarith [sq_pos_of_pos hr]
  let y:=(1-Real.sqrt (1-z))/2
  have hsq := Real.sq_sqrt (show 0≤1-z by linarith)
  have hroot := Real.sqrt_nonneg (1-z)
  have hy : 0≤y := by dsimp [y]; nlinarith
  have hy8 : y≤1/8 := by dsimp [y]; nlinarith
  have hid : z=4*y*(1-y) := by dsimp [y]; nlinarith
  have hyz : y≤2*z/7 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy8)]
  have hsqz : y^2≤(2*z/7)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (show 0≤2*z/7+y by linarith)]
  have hb := lower_with_coeff (C:=1) hp hp1 hy (by linarith) (by nlinarith)
  have hy4 : y+y^2≤z/4+z^2/6 := by nlinarith [sq_nonneg z]
  have hrem : 1-p*z/4-p*z^2/6 ≤ (1-y)^p := by
    have hh := mul_le_mul_of_nonneg_left hy4 hp.le
    nlinarith only [hb,hh,sq_nonneg (p*y)]
  have hfac : 2≤(2-p)*(3-p) := by nlinarith [sq_nonneg (1-p)]
  have hcoef : r^4/6 ≤ (1-p)*(2-p)*(3-p)/24 := by
    have h := mul_le_mul_of_nonneg_left hfac (show 0≤1-p by linarith)
    dsimp [p] at h ⊢
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hrr)]
  have hmul := mul_le_mul_of_nonneg_right hcoef (show 0≤p*t^4 by positivity)
  have hquad := power_mean_quartic hp hp1 ht ht'
  have hmerge : ((1+t)^p+(1-t)^p)/2 ≤ 1-p*z/4-p*z^2/6 := by
    dsimp [p,z] at hquad hmul ⊢
    linarith only [hquad,hmul]
  have he : 1-y=(1+Real.sqrt (1-z))/2 := by dsimp [y]; ring
  rw [he] at hrem
  exact hmerge.trans hrem

theorem two_point_inverse_square {r t : ℝ} (hr : 0<r) (hr' : r≤1/2) (ht : 0≤t) (ht' : t<1) :
    let p:=1-3*r^2
    ((1+t)^p+(1-t)^p)/2 ≤ ((1-r^2*t^2)/Real.sqrt (1+r^2*t^2))^p := by
  intro p
  let z:=r^2*t^2
  have hrr : r^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤1/2+r by linarith)]
  have htt : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (show 0≤1+t by linarith)]
  have hz : 0≤z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz1 : z≤1/4 := le_trans (by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left htt (sq_nonneg r)]) hrr
  have hp : 0<p := by dsimp [p]; linarith
  have hp1 : p<1 := by dsimp [p]; nlinarith [sq_pos_of_pos hr]
  let y:=1-(1-z)/Real.sqrt (1+z)
  have hsq := Real.sq_sqrt (show 0≤1+z by linarith)
  have hroot := Real.sqrt_pos.2 (show 0<1+z by linarith)
  have hs1 : 1≤Real.sqrt (1+z) := by nlinarith
  have hs2 : Real.sqrt (1+z)≤1+z/2 := by nlinarith [sq_nonneg (Real.sqrt (1+z)-1)]
  have hy : 0≤y := by dsimp [y]; rw [sub_nonneg,div_le_one hroot]; linarith
  have hyz : y≤3*z/2 := by
    dsimp [y]
    suffices h : 1-3*z/2 ≤ (1-z)/Real.sqrt (1+z) by linarith
    apply (le_div_iff₀ hroot).2
    calc (1-3*z/2)*Real.sqrt (1+z) ≤ (1-3*z/2)*(1+z/2) :=
           mul_le_mul_of_nonneg_left hs2 (by linarith)
         _ ≤ _ := by nlinarith [sq_nonneg z]
  have hy8 : y≤3/8 := by linarith
  have hsqz : y^2≤(3*z/2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (show 0≤3*z/2+y by linarith)]
  have hb := lower_with_coeff (C:=4/3) hp hp1 hy (by linarith) (by nlinarith [sq_nonneg (3/8-y)])
  have hrem : 1-3*p*z/2-3*p*(1-p)*z^2 ≤ (1-y)^p := by
    have h1 := mul_le_mul_of_nonneg_left hyz hp.le
    have h2 := mul_le_mul_of_nonneg_left hsqz (show 0≤p*(1-p) from mul_nonneg hp.le (by linarith))
    linarith only [hb,h1,h2]
  have hcoef : 3*r^4≤(2-p)*(3-p)/24 := by
    dsimp [p]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hrr)]
  have hmul := mul_le_mul_of_nonneg_right hcoef (show 0≤p*(1-p)*t^4 from
    mul_nonneg (mul_nonneg hp.le (by linarith)) (by positivity))
  have hquad := power_mean_quartic hp hp1 ht ht'
  have hmerge : ((1+t)^p+(1-t)^p)/2 ≤ 1-3*p*z/2-3*p*(1-p)*z^2 := by
    dsimp [p,z] at hquad hmul ⊢
    linarith only [hquad,hmul]
  have he : 1-y=(1-z)/Real.sqrt (1+z) := by dsimp [y]; ring
  rw [he] at hrem
  exact hmerge.trans hrem

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open private avg avg_const avg_const_mul avg_add avg_mono avg_succ T T_succ_cons T_const_mul
  T_add T_const bit kernel from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability

noncomputable def pairMean (s a b : ℝ) : ℝ := ((a^s+b^s)/2)^s⁻¹

private theorem weighted_power_mean {s w v x y : ℝ} (hs : s<1) (hs0 : s≠0)
    (hw : 0<w) (hv : 0<v) (hwv : w+v=1) (hx : 0<x) (hy : 0<y) :
    (w*x^s+v*y^s)^s⁻¹ ≤ w*x+v*y := by
  have hxs := Real.rpow_pos_of_pos hx s
  have hys := Real.rpow_pos_of_pos hy s
  rcases hs0.lt_or_gt with hn | hp
  · have g1 := Real.geom_mean_le_arith_mean2_weighted hw.le hv.le hx.le hy.le hwv
    have g2 := Real.geom_mean_le_arith_mean2_weighted hw.le hv.le hxs.le hys.le hwv
    have hre : (x^s)^w*(y^s)^v=(x^w*y^v)^s := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)]
      simp only [← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, mul_comm s]
    rw [hre] at g2
    have gm : 0<x^w*y^v := mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    have hi := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos gm s) g2 (inv_nonpos.mpr hn.le)
    rw [Real.rpow_rpow_inv gm.le hs0] at hi
    exact hi.trans g1
  · have h1 : 1 ≤ s⁻¹ := (one_le_inv₀ hp).2 hs.le
    have h := (convexOn_rpow h1).2 (show x^s ∈ Set.Ici 0 from hxs.le)
      (show y^s ∈ Set.Ici 0 from hys.le) hw.le hv.le hwv
    simpa only [smul_eq_mul, Real.rpow_rpow_inv hx.le hs0, Real.rpow_rpow_inv hy.le hs0] using h

private theorem pairMean_support {s a b x y : ℝ} (hs : s<1) (hs0 : s≠0)
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) :
    pairMean s x y ≤ pairMean s a b *
      (a^s/(a^s+b^s)*(x/a) + b^s/(a^s+b^s)*(y/b)) := by
  let w:=a^s/(a^s+b^s)
  let v:=b^s/(a^s+b^s)
  have has := Real.rpow_pos_of_pos ha s
  have hbs := Real.rpow_pos_of_pos hb s
  have hd := add_pos has hbs
  have hw : 0<w := div_pos has hd
  have hv : 0<v := div_pos hbs hd
  have hwv : w+v=1 := by dsimp [w,v]; field_simp
  have h := weighted_power_mean hs hs0 hw hv hwv (div_pos hx ha) (div_pos hy hb)
  have hr : w*(x/a)^s+v*(y/b)^s=(x^s+y^s)/(a^s+b^s) := by
    dsimp [w,v]
    rw [Real.div_rpow hx.le ha.le,Real.div_rpow hy.le hb.le]
    field_simp
  rw [hr] at h
  calc pairMean s x y = pairMean s a b * ((x^s+y^s)/(a^s+b^s))^s⁻¹ := by
         unfold pairMean
         rw [← Real.mul_rpow (by positivity) (by positivity)]
         congr 1
         field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity) _)

theorem pairMean_jensen {n : ℕ} (s : ℝ) (hs : s<1) (hs0 : s≠0)
    (f g : Cube n → ℝ) (hf : ∀ x, 0<f x) (hg : ∀ x, 0<g x) :
    avg (fun x => pairMean s (f x) (g x)) ≤ pairMean s (avg f) (avg g) := by
  have avpos : ∀ h : Cube n → ℝ, (∀ x, 0<h x) → 0<avg h := by
    intro h hh
    unfold avg
    exact mul_pos (by positivity) (Finset.sum_pos (fun x _ => hh x) Finset.univ_nonempty)
  let a:=avg f
  let b:=avg g
  have ha : 0<a := avpos f hf
  have hb : 0<b := avpos g hg
  let w:=a^s/(a^s+b^s)
  let v:=b^s/(a^s+b^s)
  have hwv : w+v=1 := by
    have hd := add_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb s)
    dsimp only [w,v]; field_simp
  have hp := avg_mono (g:=fun x => pairMean s (f x) (g x))
    (h:=fun x => pairMean s a b * ((w/a)*f x + (v/b)*g x)) (by
      intro x
      calc _ ≤ _ := pairMean_support hs hs0 ha hb (hf x) (hg x)
           _ = _ := by dsimp only [w,v]; ring)
  rw [avg_const_mul,avg_add,avg_const_mul,avg_const_mul] at hp
  change _ ≤ pairMean s a b * (w/a*a+v/b*b) at hp
  rwa [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hb.ne',hwv,mul_one] at hp

private theorem pairMean_mono {s a b A B : ℝ} (hs0 : s≠0) (ha : 0<a) (hb : 0<b)
    (hA : a≤A) (hB : b≤B) : pairMean s a b ≤ pairMean s A B := by
  unfold pairMean
  have hAp := ha.trans_le hA
  have hBp := hb.trans_le hB
  rcases hs0.lt_or_gt with hn | hp
  · refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (inv_nonpos.mpr hn.le)
    exact div_le_div_of_nonneg_right
      (add_le_add (Real.rpow_le_rpow_of_nonpos ha hA hn.le) (Real.rpow_le_rpow_of_nonpos hb hB hn.le)) (by norm_num)
  · apply Real.rpow_le_rpow (by positivity) _ (inv_nonneg.mpr hp.le)
    exact div_le_div_of_nonneg_right
      (add_le_add (Real.rpow_le_rpow ha.le hA hp.le) (Real.rpow_le_rpow hb.le hB hp.le)) (by norm_num)

private theorem avg_halves {n : ℕ} (a b : Cube n → ℝ) :
    avg (fun x => (a x+b x)/2)=(avg a+avg b)/2 := by
  unfold avg
  rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]

private theorem avg_strict_pos {n : ℕ} {a : Cube n → ℝ} (ha : ∀ x, 0<a x) :
    0<avg a := by
  unfold avg
  exact mul_pos (by positivity) (Finset.sum_pos (fun x _ => ha x) Finset.univ_nonempty)

private theorem T_strict_pos {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r<1) {a : Cube n → ℝ}
    (ha : ∀ x, 0<a x) (x : Cube n) : 0<T r a x := by
  refine Finset.sum_pos (fun y _ => mul_pos (ha y) ?_) Finset.univ_nonempty
  unfold kernel
  exact Finset.prod_pos fun i _ => by split_ifs <;> linarith

noncomputable def mix (r a b : ℝ) := (1+r)/2*a+(1-r)/2*b

private theorem noise_section {n : ℕ} (r : ℝ) (h : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    T r h (Fin.cons b x)=T r (fun y => mix r (h (Fin.cons b y)) (h (Fin.cons (!b) y))) x := by
  rw [T_succ_cons, ← T_const_mul, ← T_add]
  congr 1
  funext y
  cases b <;> simp [bit,mix] <;> ring

theorem tensorize_power_mean {r p s : ℝ} (hr : 0<r) (hr' : r<1) (hs : s<1) (hs0 : s≠0)
    (hbit : ∀ a b : ℝ, 0<a → 0<b → (a^p+b^p)/2 ≤ pairMean s ((mix r a b)^p) ((mix r b a)^p))
    {n : ℕ} (h : Cube n → ℝ) (hh : ∀ x, 0<h x) :
    avg (fun x => (h x)^p) ≤ (avg (fun x => ((T r h x)^p)^s))^s⁻¹ := by
  induction n with
  | zero =>
    have he : h = fun _ => h default := funext fun x => congrArg h (Subsingleton.elim x default)
    rw [he]
    simp only [T_const, avg_const, Real.rpow_rpow_inv (Real.rpow_nonneg (hh default).le p) hs0, le_refl]
  | succ n ih =>
    let f : Bool → Cube n → ℝ := fun b x => h (Fin.cons b x)
    let v : Bool → Cube n → ℝ := fun b x => mix r (f b x) (f (!b) x)
    have hv : ∀ b x, 0<v b x := by
      intro b x
      dsimp [v,mix,f]
      exact add_pos (mul_pos (by linarith) (hh _)) (mul_pos (by linarith) (hh _))
    let m : Bool → ℝ := fun b => avg (fun x => ((T r (v b) x)^p)^s)
    have hm : ∀ b : Bool, 0 < m b := fun b => avg_strict_pos
      (fun x => Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (T_strict_pos hr hr' (hv b) x) p) s)
    have hsec : ∀ b, avg (fun x => (v b x)^p) ≤ (m b)^s⁻¹ := fun b => ih (v b) (hv b)
    have hout : avg (fun x => ((T r h x)^p)^s)=(m true+m false)/2 := by
      rw [avg_succ]
      simp only [noise_section]
      rfl
    rw [hout]
    calc avg (fun x => (h x)^p) = avg (fun x => ((f true x)^p+(f false x)^p)/2) := by
           rw [avg_succ,avg_halves]
         _ ≤ avg (fun x => pairMean s ((v true x)^p) ((v false x)^p)) :=
           avg_mono fun x => hbit _ _ (hh _) (hh _)
         _ ≤ pairMean s (avg (fun x => (v true x)^p)) (avg (fun x => (v false x)^p)) :=
           pairMean_jensen s hs hs0 _ _ (fun x => Real.rpow_pos_of_pos (hv true x) p)
             (fun x => Real.rpow_pos_of_pos (hv false x) p)
         _ ≤ pairMean s ((m true)^s⁻¹) ((m false)^s⁻¹) :=
           pairMean_mono hs0 (avg_strict_pos (fun x => Real.rpow_pos_of_pos (hv true x) p))
             (avg_strict_pos (fun x => Real.rpow_pos_of_pos (hv false x) p)) (hsec true) (hsec false)
         _ = _ := by unfold pairMean; rw [Real.rpow_inv_rpow (hm true).le hs0,Real.rpow_inv_rpow (hm false).le hs0]

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open private avg avg_add avg_const avg_const_mul avg_mono avg_nonneg T T_add T_const T_const_mul
  from OMAReductions.R_arxiv_2410_10147_R1
namespace YuHalfStability

private theorem pairMean_scale {q c x y : ℝ} (hq : q≠0) (hc : 0<c) (hx : 0<x) (hy : 0<y) :
    pairMean q (c*x) (c*y)=c*pairMean q x y := by
  unfold pairMean
  rw [Real.mul_rpow hc.le hx.le,Real.mul_rpow hc.le hy.le,← mul_add,mul_div_assoc,
      Real.mul_rpow (Real.rpow_nonneg hc.le _) (by positivity),Real.rpow_rpow_inv hc.le hq]

private theorem pairMean_powers {p q x y : ℝ} (hp : p≠0) (hx : 0<x) (hy : 0<y) :
    pairMean (q/p) (x^p) (y^p) = (pairMean q x y)^p := by
  unfold pairMean
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le,show p*(q/p)=q by field_simp,
      ← Real.rpow_mul (by positivity)]
  congr 1
  simp [div_eq_mul_inv,mul_comm]

private theorem lift_normalized {r p q : ℝ} (hr : 0<r) (hr' : r<1) (hp : 0<p) (hq : q≠0)
    (hn : ∀ t : ℝ, 0≤t → t<1 →
      ((1+t)^p+(1-t)^p)/2 ≤ (pairMean q (1+r*t) (1-r*t))^p)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (a^p+b^p)/2 ≤ pairMean (q/p) ((mix r a b)^p) ((mix r b a)^p) := by
  have ord : ∀ x y, 0<y → y≤x →
      (x^p+y^p)/2 ≤ pairMean (q/p) ((mix r x y)^p) ((mix r y x)^p) := by
    intro x y hy hxy
    have hx := lt_of_lt_of_le hy hxy
    let c:=(x+y)/2
    let t:=(x-y)/(x+y)
    have hc : 0<c := by dsimp [c]; linarith
    have ht : 0≤t := div_nonneg (by linarith) (by linarith)
    have ht' : t<1 := (div_lt_one (by linarith)).2 (by linarith)
    have hpz : 0<1+r*t := by nlinarith [mul_nonneg hr.le ht]
    have hmz : 0<1-r*t := by nlinarith [mul_pos hr (sub_pos.mpr ht')]
    have hsum : x+y≠0 := by linarith
    have hx' : x=c*(1+t) := by dsimp [c,t]; field_simp; ring
    have hy' : y=c*(1-t) := by dsimp [c,t]; field_simp; ring
    have hm1 : mix r x y=c*(1+r*t) := by unfold mix; rw [hx',hy']; ring
    have hm2 : mix r y x=c*(1-r*t) := by unfold mix; rw [hx',hy']; ring
    rw [hm1,hm2,pairMean_powers hp.ne' (mul_pos hc hpz) (mul_pos hc hmz),
      pairMean_scale hq hc hpz hmz]
    have hpn := hn t ht ht'
    have hpm : 0 < pairMean q (1+r*t) (1-r*t) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.mul_rpow hc.le hpm.le]
    calc (x^p+y^p)/2 = c^p*(((1+t)^p+(1-t)^p)/2) := by
           conv_lhs => rw [hx',hy',Real.mul_rpow hc.le (by linarith),Real.mul_rpow hc.le (by linarith)]
           ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hpn (Real.rpow_nonneg hc.le _)
  rcases le_total b a with hba | hab
  · exact ord a b hb hba
  · simpa only [pairMean,add_comm] using ord b a ha hab

private theorem eval_half {x : ℝ} (hx : 0≤x) (hx' : x<1) :
    pairMean (1/2) (1+x) (1-x)=(1+Real.sqrt (1-x^2))/2 := by
  have hp : 0≤1+x := by linarith
  have hm : 0≤1-x := by linarith
  have hprod : Real.sqrt (1+x)*Real.sqrt (1-x)=Real.sqrt (1-x^2) := by
    rw [← Real.sqrt_mul hp]
    congr 1; ring
  unfold pairMean
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,show ((1/2:ℝ)⁻¹)=2 by norm_num,Real.rpow_two]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hm]

private theorem eval_neg {x : ℝ} (hx : 0≤x) (hx' : x<1) :
    pairMean (-2) (1+x) (1-x)=(1-x^2)/Real.sqrt (1+x^2) := by
  have hp : 0<1+x := by linarith
  have hm : 0<1-x := by linarith
  have hxx : 0<1-x^2 := by nlinarith [mul_pos hp hm]
  have hbase : ((1+x)^(-2:ℝ)+(1-x)^(-2:ℝ))/2=(1+x^2)/(1-x^2)^2 := by
    rw [Real.rpow_neg hp.le,Real.rpow_neg hm.le,Real.rpow_two,Real.rpow_two]
    field_simp [hp.ne',hm.ne',hxx.ne']; ring
  unfold pairMean
  rw [hbase,show ((-2:ℝ)⁻¹)= -(1/2) by norm_num,Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hxx.le,inv_div]

theorem cube_reverse_half {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r≤1/2)
    (h : Cube n → ℝ) (hh : ∀ x, 0<h x) :
    let p:=1-r^2/2
    avg (fun x => (h x)^p) ≤ (avg (fun x => Real.sqrt (T r h x)))^(2*p) := by
  intro p
  have hr2 : r^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤1/2+r by linarith)]
  have hp : 1/2<p := by dsimp [p]; linarith
  have hp0 : 0<p := by linarith
  have hbit := lift_normalized (p:=p) (q:=1/2) hr (by linarith) hp0 (by norm_num) (by
    intro t ht ht'
    rw [eval_half (mul_nonneg hr.le ht) (by nlinarith [mul_pos hr (sub_pos.mpr ht')]),mul_pow]
    exact two_point_half hr hr' ht ht')
  have hmain := tensorize_power_mean hr (by linarith) ((div_lt_one hp0).2 hp)
    (div_ne_zero (show (1/2:ℝ)≠0 by norm_num) hp0.ne') hbit h hh
  have hnoise : ∀ x, 0<T r h x := T_strict_pos hr (by linarith) hh
  have hrew : ∀ x, ((T r h x)^p)^((1/2)/p) = Real.sqrt (T r h x) := by
    intro x; rw [← Real.rpow_mul (hnoise x).le,Real.sqrt_eq_rpow]; congr 1; field_simp
  simp_rw [hrew] at hmain
  rwa [show (((1/2:ℝ)/p)⁻¹)=2*p by field_simp] at hmain

theorem cube_reverse_inverse_square {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r≤1/2)
    (h : Cube n → ℝ) (hh : ∀ x, 0<h x) :
    let p:=1-3*r^2
    avg (fun x => ((T r h x)^2)⁻¹) ≤ (avg (fun x => (h x)^p))^((-2)/p) := by
  intro p
  have hr2 : r^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤1/2+r by linarith)]
  have hp0 : 0<p := by dsimp [p]; linarith
  have hbit := lift_normalized (p:=p) (q:=-2) hr (by linarith) hp0 (by norm_num) (by
    intro t ht ht'
    rw [eval_neg (mul_nonneg hr.le ht) (by nlinarith [mul_pos hr (sub_pos.mpr ht')]),mul_pow]
    exact two_point_inverse_square hr hr' ht ht')
  have hs : (-2:ℝ)/p < 0 := div_neg_of_neg_of_pos (by norm_num) hp0
  have hmain := tensorize_power_mean hr (by linarith) (show (-2:ℝ)/p<1 by linarith) hs.ne hbit h hh
  have hnoise : ∀ x, 0<T r h x := T_strict_pos hr (by linarith) hh
  have hrew : ∀ x, ((T r h x)^p)^((-2)/p) = ((T r h x)^2)⁻¹ := by
    intro x; rw [← Real.rpow_mul (hnoise x).le,show p*((-2)/p) = -2 by field_simp,
      Real.rpow_neg (hnoise x).le, Real.rpow_two]
  simp_rw [hrew] at hmain
  have hav := avg_strict_pos (fun x => Real.rpow_pos_of_pos (hh x) p)
  have hav' := avg_strict_pos (fun x => inv_pos.mpr (sq_pos_of_pos (hnoise x)))
  have hh' := Real.rpow_le_rpow_of_nonpos hav hmain hs.le
  rwa [Real.rpow_inv_rpow hav'.le hs.ne] at hh'

theorem cube_reverse_half_nonnegative {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r≤1/2)
    (h : Cube n → ℝ) (hh : ∀ x, 0≤h x) :
    let p:=1-r^2/2
    avg (fun x => (h x)^p) ≤ (avg (fun x => Real.sqrt (T r h x)))^(2*p) := by
  intro p
  have hr2 : r^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤1/2+r by linarith)]
  have hp : 0<p := by dsimp [p]; linarith
  let F:=fun a : ℝ => avg (fun x => (h x+a)^p)
  let G:=fun a : ℝ => (avg (fun x => Real.sqrt (T r h x+a)))^(2*p)
  have hF : Continuous F := by unfold F avg; fun_prop (disch := positivity)
  have hG : Continuous G := by unfold G avg; fun_prop (disch := positivity)
  have hhpos : Set.Ioi (0:ℝ) ⊆ {a | F a ≤ G a} := by
    intro a ha
    have hpos : 0<a := ha
    have hh' := cube_reverse_half hr hr' (fun x => h x+a) (fun x => add_pos_of_nonneg_of_pos (hh x) hpos)
    have hs : ∀ x, T r (fun y => h y+a) x=T r h x+a := fun x => by
      rw [T_add,T_const]
    simp_rw [hs] at hh'
    exact hh'
  have hclosed := closure_minimal hhpos (isClosed_le hF hG)
  have hz : (0:ℝ) ∈ closure (Set.Ioi 0) := by simp
  have hzero : F 0≤G 0 := hclosed hz
  simpa only [F,G,add_zero] using hzero

theorem balanced_inverse_moment {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r≤1/2)
    (g : Cube n → ℝ) (hg : ∀ x, g x=1 ∨ g x= -1) (hm : avg g=0) :
    let p:=1-3*r^2
    avg (fun x => ((1+9/10*T r g x)^2)⁻¹) ≤ (((1+(9/10:ℝ))^p+(1-(9/10:ℝ))^p)/2)^((-2)/p) := by
  intro p
  let A : ℝ := 9/10
  let plus := (1+A)^p
  let minus := (1-A)^p
  have h := cube_reverse_inverse_square hr hr' (fun x => 1+A*g x) (by
    intro x; rcases hg x with h|h <;> rw [h] <;> norm_num [A])
  have ht : ∀ x, T r (fun y => 1+A*g y) x=1+A*T r g x := fun x => by
    rw [T_add,T_const,T_const_mul]
  have hfun : (fun x => (1+A*g x)^p) = fun x => (plus+minus)/2+(plus-minus)/2*g x := by
    funext x; rcases hg x with h|h <;> rw [h] <;> simp [plus,minus,sub_eq_add_neg] <;> ring
  simp_rw [ht] at h
  change _ ≤ (avg (fun x => (1+A*g x)^p))^((-2)/p) at h
  rw [hfun,avg_add,avg_const,avg_const_mul,hm,mul_zero,add_zero] at h
  exact h

theorem dictator_section_bound {n : ℕ} {r t δ : ℝ} (hr : 0<r) (hr' : r≤1/2)
    (ht : 0<t) (ht' : t<1) (hδ : 0≤δ) (hδ' : δ≤1/2)
    (a b : Cube n → ℝ) (ha : ∀ x, a x=0 ∨ a x=1) (hb : ∀ x, b x=0 ∨ b x=1)
    (hmeanA : avg a=1-δ) (hmeanB : avg b=δ) :
    let p:=1-r^2/2
    (δ+(1-2*δ)*t^p)^((2*p)⁻¹) ≤ avg (fun x => Real.sqrt (T r (fun y => t*a y+(1-t)*b y) x)) := by
  intro p
  have hr2 : r^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0≤1/2+r by linarith)]
  have hp : 0<p := by dsimp [p]; linarith
  have hp1 : p≤1 := by dsimp [p]; nlinarith [sq_nonneg r]
  have hpt : t≤t^p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht'.le hp1
  have hpc : 1-t≤(1-t)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (show 0<1-t by linarith) (show 1-t≤1 by linarith) hp1
  have hmono := avg_mono (g:=fun x => t^p*a x+(1-t^p)*b x)
    (h:=fun x => (t*a x+(1-t)*b x)^p) (by
      intro x
      rcases ha x with h|h <;> rcases hb x with k|k <;>
        simp only [h,k,mul_zero,mul_one,zero_add,add_zero,add_sub_cancel,
          Real.zero_rpow hp.ne',Real.one_rpow,le_refl] <;> linarith)
  rw [avg_add,avg_const_mul,avg_const_mul,hmeanA,hmeanB] at hmono
  let g:=fun x => t*a x+(1-t)*b x
  have hrev := cube_reverse_half_nonnegative hr hr' g (by
    intro x; dsimp [g]; rcases ha x with h|h <;> rcases hb x with k|k <;> rw [h,k] <;> linarith)
  have hmain : δ+(1-2*δ)*t^p ≤ (avg (fun x => Real.sqrt (T r g x)))^(2*p) := by
    calc _ = t^p*(1-δ)+(1-t^p)*δ := by ring
         _ ≤ avg (fun x => (g x)^p) := hmono
         _ ≤ _ := hrev
  exact (Real.rpow_inv_le_iff_of_pos
    (add_nonneg hδ (mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _)))
    (avg_nonneg fun x => Real.sqrt_nonneg _) (by positivity)).2 hmain

end YuHalfStability
end

section
namespace YuHalfStability.Tile

structure Aff where
  c : ℤ
  x : ℤ
  y : ℤ
  e : ℤ

def absI (x : ℤ) := (x.natAbs : ℤ)
def rad (a : Aff) := absI a.x+absI a.y+a.e
def K (k : ℤ) : Aff := ⟨k,0,0,0⟩
def add (a b : Aff) : Aff := ⟨a.c+b.c,a.x+b.x,a.y+b.y,a.e+b.e⟩
def neg (a : Aff) : Aff := ⟨-a.c,-a.x,-a.y,a.e⟩
def sub (a b : Aff) := add a (neg b)
def scale (k : ℤ) (a : Aff) : Aff := ⟨k*a.c,k*a.x,k*a.y,absI k*a.e⟩
def mul (a b : Aff) : Aff :=
  ⟨a.c*b.c,a.c*b.x+b.c*a.x,a.c*b.y+b.c*a.y,
    absI a.c*b.e+absI b.c*a.e+rad a*rad b⟩

def rep (u v z : ℝ) (a : Aff) := |z-(a.c+a.x*u+a.y*v)| ≤ (a.e:ℝ)
private theorem cast_abs (k : ℤ) : (absI k:ℝ)=|(k:ℝ)| := by
  rw [show absI k = |k| from Int.natCast_natAbs k,Int.cast_abs]

private theorem rep_rad {u v z : ℝ} {a : Aff} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : rep u v z a) : |z-(a.c:ℝ)| ≤ (rad a:ℝ) := by
  have hr : z-a.c=(z-(a.c+a.x*u+a.y*v))+a.x*u+a.y*v := by ring
  rw [hr]
  calc _ ≤ |z-(a.c+a.x*u+a.y*v)|+|a.x*u|+|a.y*v| := (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
       _ ≤ _ := by
         unfold rad; push_cast; simp only [cast_abs,abs_mul]
         unfold rep at h
         nlinarith only [h, mul_le_mul_of_nonneg_left hu (abs_nonneg (a.x:ℝ)),
           mul_le_mul_of_nonneg_left hv (abs_nonneg (a.y:ℝ))]

private theorem repK (u v : ℝ) (k : ℤ) : rep u v (k:ℝ) (K k) := by simp [rep,K]
private theorem repAdd {u v z w : ℝ} {a b : Aff} (ha : rep u v z a) (hb : rep u v w b) :
    rep u v (z+w) (add a b) := by
  unfold rep add; push_cast
  calc _ = |(z-(a.c+a.x*u+a.y*v))+(w-(b.c+b.x*u+b.y*v))| := by congr 1; ring
       _ ≤ _ := (abs_add_le ..).trans (add_le_add ha hb)
private theorem repNeg {u v z : ℝ} {a : Aff} (ha : rep u v z a) : rep u v (-z) (neg a) := by
  unfold rep neg; push_cast
  unfold rep at ha
  calc _ = |-(z-(a.c+a.x*u+a.y*v))| := by congr 1; ring
       _ ≤ _ := by rw [abs_neg]; exact ha
private theorem repSub {u v z w : ℝ} {a b : Aff} (ha : rep u v z a) (hb : rep u v w b) :
    rep u v (z-w) (sub a b) := by simpa [sub_eq_add_neg,sub] using repAdd ha (repNeg hb)
private theorem repScale {u v z : ℝ} {a : Aff} (k : ℤ) (ha : rep u v z a) :
    rep u v ((k:ℝ)*z) (scale k a) := by
  unfold rep scale; push_cast; rw [cast_abs]
  calc _ = |(k:ℝ)*(z-(a.c+a.x*u+a.y*v))| := by congr 1; ring
       _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
private theorem repMul {u v z w : ℝ} {a b : Aff} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (ha : rep u v z a) (hb : rep u v w b) : rep u v (z*w) (mul a b) := by
  have hz:=rep_rad hu hv ha
  have hw:=rep_rad hu hv hb
  have hr : 0 ≤ (rad a:ℝ) := (abs_nonneg _).trans hz
  unfold rep mul; push_cast; rw [cast_abs,cast_abs]
  calc _ = |(a.c:ℝ)*(w-(b.c+b.x*u+b.y*v)) + (b.c:ℝ)*(z-(a.c+a.x*u+a.y*v))+(z-a.c)*(w-b.c)| := by congr 1; ring
       _ ≤ _ := by
         refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
         simp only [abs_mul]
         exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))) (mul_le_mul hz hw (abs_nonneg _) hr)

structure Row where
  a : ℤ
  b : ℤ
  p : ℤ
  q : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  eta : ℤ
  base : ℤ

def mainAff (r : Row) (c d D : ℤ) (t s : Aff) : Aff :=
  let t2:=mul t t
  let s2:=mul s s
  let e:=sub (add t2 s2) (K (D^2))
  let o:=sub t2 s2
  let tu:=add (K (D^2)) (scale 18 t2)
  let tv:=add (K (D^2)) (scale 18 s2)
  let du:=mul tu tu
  let dv:=mul tv tv
  let main:=sub (add (scale (353553390590*D^3) (add t s)) (scale (9000*r.eta*D^2) e))
    (scale 5000 (add (add (add (add (K ((r.eta+r.b*c+r.l*c*c+r.base)*D^4))
      (scale ((r.a+r.j*c)*D^2) e)) (scale (r.k*d*D^2) o)) (scale r.p (mul e e))) (scale r.q (mul o o))))
  add (mul (mul main du) dv) (scale (250000*r.eta*D^8) (add du dv))

noncomputable def mainReal (r : Row) (c d D t s : ℝ) : ℝ :=
  let e:=t^2+s^2-D^2
  let o:=t^2-s^2
  let du:=(D^2+18*t^2)^2
  let dv:=(D^2+18*s^2)^2
  let main:=353553390590*D^3*(t+s)+9000*r.eta*D^2*e-
    5000*((r.eta+r.b*c+r.l*c*c+r.base)*D^4+(r.a+r.j*c)*D^2*e+r.k*d*D^2*o+r.p*e^2+r.q*o^2)
  main*du*dv+250000*r.eta*D^8*(du+dv)

private theorem main_rep (r : Row) (c d D : ℤ) {u v x y : ℝ} {a b : Aff}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (ha : rep u v x a) (hb : rep u v y b) :
    rep u v (mainReal r c d D x y) (mainAff r c d D a b) := by
  have ht := repMul hu hv ha ha
  have hs := repMul hu hv hb hb
  have he := repSub (repAdd ht hs) (repK u v (D^2))
  have ho := repSub ht hs
  have htu := repAdd (repK u v (D^2)) (repScale 18 ht)
  have htv := repAdd (repK u v (D^2)) (repScale 18 hs)
  have hdu := repMul hu hv htu htu
  have hdv := repMul hu hv htv htv
  have h0 := repK u v ((r.eta+r.b*c+r.l*c*c+r.base)*D^4)
  have h1 := repAdd h0 (repScale ((r.a+r.j*c)*D^2) he)
  have h2 := repAdd h1 (repScale (r.k*d*D^2) ho)
  have h3 := repAdd h2 (repScale r.p (repMul hu hv he he))
  have h4 := repAdd h3 (repScale r.q (repMul hu hv ho ho))
  have hmain := repSub (repAdd (repScale (353553390590*D^3) (repAdd ha hb)) (repScale (9000*r.eta*D^2) he)) (repScale 5000 h4)
  have hfinal := repAdd (repMul hu hv (repMul hu hv hmain hdu) hdv) (repScale (250000*r.eta*D^8) (repAdd hdu hdv))
  unfold mainAff mainReal
  push_cast at hfinal
  simpa only [sq,Int.cast_ofNat] using hfinal

def cellOK (r : Row) (c d n i j : ℤ) : Bool :=
  let a:=mainAff r c d (2*n) ⟨2*i+1,1,0,0⟩ ⟨2*j+1,0,1,0⟩
  decide (rad a ≤ a.c)

def allOK (r : Row) (c d : ℤ) : ℕ → ℤ → ℤ → ℤ → Bool
  | 0,n,i,j => cellOK r c d n i j
  | f+1,n,i,j => cellOK r c d n i j ||
      (allOK r c d f (2*n) (2*i) (2*j) && allOK r c d f (2*n) (2*i) (2*j+1) &&
       allOK r c d f (2*n) (2*i+1) (2*j) && allOK r c d f (2*n) (2*i+1) (2*j+1))

private theorem cell_sound (r : Row) (c d n i j : ℤ) (hn : 0 < n)
    {t s : ℝ} (ht : (i:ℝ) ≤ n*t ∧ n*t ≤ i+1) (hs : (j:ℝ) ≤ n*s ∧ n*s ≤ j+1)
    (h : cellOK r c d n i j = true) : 0 ≤ mainReal r c d 1 t s := by
  let D : ℤ := 2*n
  let u : ℝ := (D:ℝ)*t-(2*i+1)
  let v : ℝ := (D:ℝ)*s-(2*j+1)
  have hu : |u| ≤ 1 := by dsimp [u,D]; push_cast; rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have hv : |v| ≤ 1 := by dsimp [v,D]; push_cast; rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  let a : Aff := ⟨2*i+1,1,0,0⟩
  let b : Aff := ⟨2*j+1,0,1,0⟩
  have ha : rep u v ((D:ℝ)*t) a := by simp [a,rep,u]
  have hb : rep u v ((D:ℝ)*s) b := by simp [b,rep,v]
  let M := mainAff r c d D a b
  have hM : rad M ≤ M.c := of_decide_eq_true h
  have hM' : (rad M:ℝ) ≤ M.c := by exact_mod_cast hM
  have hE := rep_rad hu hv (main_rep r c d D hu hv ha hb)
  change |mainReal r c d D ((D:ℝ)*t) ((D:ℝ)*s)-(M.c:ℝ)| ≤ _ at hE
  have hZ : 0 ≤ mainReal r c d D ((D:ℝ)*t) ((D:ℝ)*s) := by
    rw [abs_le] at hE
    linarith [hE.1]
  have hom : mainReal r c d D ((D:ℝ)*t) ((D:ℝ)*s) = (D:ℝ)^12*mainReal r c d 1 t s := by
    unfold mainReal
    ring
  rw [hom] at hZ
  have hD : 0 < (D:ℝ) := by dsimp [D]; exact_mod_cast (show 0 < 2*n by omega)
  exact nonneg_of_mul_nonneg_right hZ (pow_pos hD 12)

theorem allOK_sound (r : Row) (c d : ℤ) (fuel : ℕ) (n i j : ℤ) (hn : 0 < n)
    {t s : ℝ} (ht : (i:ℝ) ≤ n*t ∧ n*t ≤ i+1) (hs : (j:ℝ) ≤ n*s ∧ n*s ≤ j+1)
    (h : allOK r c d fuel n i j = true) : 0 ≤ mainReal r c d 1 t s := by
  induction fuel generalizing n i j with
  | zero => exact cell_sound r c d n i j hn ht hs h
  | succ k ih =>
    simp only [allOK,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h00,h01⟩,h10⟩,h11⟩
    · exact cell_sound r c d n i j hn ht hs h
    · have h2 : (0:ℤ)<2*n := by omega
      by_cases hI : (n:ℝ)*t ≤ i+1/2
      · by_cases hJ : (n:ℝ)*s ≤ j+1/2
        · apply ih _ _ _ h2 _ _ h00 <;> push_cast <;> constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
        · apply ih _ _ _ h2 _ _ h01 <;> push_cast <;> constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
      · by_cases hJ : (n:ℝ)*s ≤ j+1/2
        · apply ih _ _ _ h2 _ _ h10 <;> push_cast <;> constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
        · apply ih _ _ _ h2 _ _ h11 <;> push_cast <;> constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]

theorem unit_sound (r : Row) (c d : ℤ) (fuel : ℕ) (h : allOK r c d fuel 1 0 0)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) : 0 ≤ mainReal r c d 1 t s := by
  apply allOK_sound r c d fuel 1 0 0 (by decide) _ _ h
  · simpa using ht
  · simpa using hs

end YuHalfStability.Tile
end

section
namespace YuHalfStability.Tile



def row2 : Row := ⟨50374987,-2325,-339589116,-13163049,3743970,268158,0,431625,99985756⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row2_mm {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row2 (-1:ℤ) (0:ℤ) 1 t s :=
  unit_sound row2 (-1) (0) 25 (by decide +kernel) ht hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row2_mp {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row2 (0:ℤ) (-1:ℤ) 1 t s :=
  unit_sound row2 (0) (-1) 25 (by decide +kernel) ht hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row2_pp {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row2 (1:ℤ) (0:ℤ) 1 t s :=
  unit_sound row2 (1) (0) 25 (by decide +kernel) ht hs

def row6 : Row := ⟨51101959,-58318,-71166294,-15518331,6404967,1638238,0,374688,99818958⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row6_mm {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row6 (-1:ℤ) (0:ℤ) 1 t s :=
  unit_sound row6 (-1) (0) 25 (by decide +kernel) ht hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row6_mp {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row6 (0:ℤ) (-1:ℤ) 1 t s :=
  unit_sound row6 (0) (-1) 25 (by decide +kernel) ht hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row6_pp {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row6 (1:ℤ) (0:ℤ) 1 t s :=
  unit_sound row6 (1) (0) 25 (by decide +kernel) ht hs

def row11 : Row := ⟨53616606,-532504,-54180289,-20163654,13009286,5795492,-13,303995,98934690⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row11_mm {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row11 (-1:ℤ) (0:ℤ) 1 t s :=
  unit_sound row11 (-1) (0) 25 (by decide +kernel) ht hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row11_mp {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row11 (0:ℤ) (-1:ℤ) 1 t s :=
  unit_sound row11 (0) (-1) 25 (by decide +kernel) ht hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row11_pp {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ mainReal row11 (1:ℤ) (0:ℤ) 1 t s :=
  unit_sound row11 (1) (0) 25 (by decide +kernel) ht hs

end YuHalfStability.Tile
end

section
namespace YuHalfStability.Scalar

structure I where
  lo : ℚ
  hi : ℚ

def Holds (A : I) (x : ℝ) : Prop := 0 ≤ A.lo ∧ (A.lo:ℝ) ≤ x ∧ x ≤ A.hi
def K (q : ℚ) : I := ⟨q,q⟩
def plus (A B : I) : I := ⟨A.lo+B.lo,A.hi+B.hi⟩
def times (A B : I) : I := ⟨A.lo*B.lo,A.hi*B.hi⟩
def powNat (A : I) (k : ℕ) : I := ⟨A.lo^k,A.hi^k⟩
def rootApprox (a : ℚ) : ℚ := ((a.num.toNat*(2^120)/a.den).sqrt:ℚ)/2^60
def rootLo (a : ℚ) : ℚ :=
  let q:=rootApprox a
  if 0≤q ∧ q*q≤a then q else 0
def rootHi (a : ℚ) : ℚ :=
  let q:=rootApprox a+1/2^60
  if 0≤q ∧ a≤q*q then q else 1+|a|
def root (A : I) : I := ⟨rootLo A.lo,rootHi A.hi⟩

theorem holdsK (q : ℚ) (h : 0≤q) : Holds (K q) q := ⟨h,le_rfl,le_rfl⟩
theorem holdsPlus {A B : I} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (plus A B) (x+y) := by
  exact ⟨add_nonneg h.1 g.1,by simpa [plus] using add_le_add h.2.1 g.2.1,
    by simpa [plus] using add_le_add h.2.2 g.2.2⟩
theorem holdsTimes {A B : I} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (times A B) (x*y) := by
  have ha : (0:ℝ) ≤ A.lo := by exact_mod_cast h.1
  have hb : (0:ℝ) ≤ B.lo := by exact_mod_cast g.1
  exact ⟨mul_nonneg h.1 g.1,by simpa [times] using mul_le_mul h.2.1 g.2.1 hb (ha.trans h.2.1),
    by simpa [times] using mul_le_mul h.2.2 g.2.2 (hb.trans g.2.1) ((ha.trans h.2.1).trans h.2.2)⟩
theorem holdsNat {A : I} {x : ℝ} (h : Holds A x) (k : ℕ) : Holds (powNat A k) (x^k) := by
  have ha : (0:ℝ) ≤ A.lo := by exact_mod_cast h.1
  exact ⟨pow_nonneg h.1 _,by simpa [powNat] using pow_le_pow_left₀ ha h.2.1 k,
    by simpa [powNat] using pow_le_pow_left₀ (ha.trans h.2.1) h.2.2 k⟩
theorem holdsRoot {A : I} {x : ℝ} (h : Holds A x) : Holds (root A) (Real.sqrt x) := by
  have ha : (0:ℝ) ≤ A.lo := by exact_mod_cast h.1
  have hx := Real.sq_sqrt (ha.trans h.2.1)
  have hp := Real.sqrt_nonneg x
  constructor
  · dsimp [root,rootLo]; split_ifs with hq
    · exact hq.1
    · exact le_rfl
  constructor
  · dsimp [root,rootLo]; split_ifs with hq
    · have hq' : ((rootApprox A.lo:ℚ):ℝ)*rootApprox A.lo ≤ A.lo := by exact_mod_cast hq.2
      nlinarith [h.2.1]
    · simpa using hp
  · dsimp [root,rootHi]; split_ifs with hq
    · let q:=rootApprox A.hi+1/2^60
      have hq0 : (0:ℝ)≤(q:ℝ) := by exact_mod_cast hq.1
      have hq' : (A.hi:ℝ)≤(q:ℝ)*q := by exact_mod_cast hq.2
      change Real.sqrt x ≤ (q:ℝ)
      nlinarith [h.2.2]
    · push_cast
      have hh := h.2.2.trans (le_abs_self (A.hi:ℝ))
      nlinarith [abs_nonneg (A.hi:ℝ),sq_nonneg (|(A.hi:ℝ)|)]

def powD (A : I) : ℕ → ℕ → I
  | 0,k => powNat A k
  | m+1,k => if k<2^m then root (powD A m k)
      else root (times A (powD A m (k-2^m)))

theorem holdsD {A : I} {x : ℝ} (h : Holds A x) (hx : 0<x) (m k : ℕ) :
    Holds (powD A m k) (x^((k:ℝ)/2^m)) := by
  induction m generalizing k with
  | zero => simpa [powD] using holdsNat h k
  | succ m ih =>
    rw [powD]; split_ifs with hk
    · have he := holdsRoot (ih k)
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le] at he
      convert he using 2 <;> ring
    · have he := holdsRoot (holdsTimes h (ih (k-2^m)))
      have hk' : (2:ℕ)^m≤k := by omega
      have heq : x*x^(((k-2^m:ℕ):ℝ)/2^m) = x^(1+(((k-2^m:ℕ):ℝ)/2^m)) := by rw [Real.rpow_add hx,Real.rpow_one]
      rw [heq,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le] at he
      rw [Nat.cast_sub hk',Nat.cast_pow,Nat.cast_ofNat] at he
      convert he using 2 <;> field_simp <;> ring

def bits : ℕ := 18
def powI (A E : I) : I :=
  let N:ℚ:=2^bits
  let kl:ℕ:=⌊E.lo*N⌋.toNat
  let kh:ℕ:=⌈E.hi*N⌉.toNat
  if (kl:ℚ)/N≤E.lo ∧ E.hi≤(kh:ℚ)/N then
    ⟨(powD A bits kh).lo,(powD A bits kl).hi⟩
  else ⟨0,1⟩

theorem holdsPow {A E : I} {x e : ℝ} (h : Holds A x) (g : Holds E e)
    (hx : 0<x) (hx' : x≤1) : Holds (powI A E) (x^e) := by
  let N:ℚ:=2^bits
  let kl:ℕ:=⌊E.lo*N⌋.toNat
  let kh:ℕ:=⌈E.hi*N⌉.toNat
  have hl:=holdsD h hx bits kl
  have hh:=holdsD h hx bits kh
  dsimp only [powI]
  split_ifs with htest
  · have hq1 : (kl:ℚ)/(2:ℚ)^bits ≤ E.lo := htest.1
    have hq2 : E.hi ≤ (kh:ℚ)/(2:ℚ)^bits := htest.2
    have hl' : (kl:ℝ)/2^bits ≤ E.lo := by
      simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 hq1
    have hh' : (E.hi:ℝ) ≤ (kh:ℝ)/2^bits := by
      simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 hq2
    exact ⟨hh.1,hh.2.1.trans (Real.rpow_le_rpow_of_exponent_ge hx hx' (g.2.2.trans hh')),
      (Real.rpow_le_rpow_of_exponent_ge hx hx' (hl'.trans g.2.1)).trans hl.2.2⟩
  · have he : (0:ℝ) ≤ E.lo := by exact_mod_cast g.1
    exact ⟨le_rfl,by simpa using Real.rpow_nonneg hx.le e,
      by simpa using Real.rpow_le_one hx.le hx' (he.trans g.2.1)⟩

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar

def pm (l h : ℚ) : I := ⟨(1-h)/2,(1-l)/2⟩
def pp (l h : ℚ) : I := ⟨(1+l)/2,(1+h)/2⟩
def B (l h : ℚ) : I := ⟨1-h^2/2,1-l^2/2⟩
def E (l h : ℚ) : I := ⟨1/(2*(1-l^2/2)),1/(2*(1-h^2/2))⟩
def weighted (X b e : I) := powI (plus (K (11/50)) (times (K (14/25)) (powI X b))) e
def localTest (l h : ℚ) : Bool :=
  let x:=pm l h
  let y:=pp l h
  let b:=B l h
  let e:=E l h
  decide ((root x).hi+(root y).hi≤(weighted x b e).lo+(weighted y b e).lo)

noncomputable def localClaim (r : ℝ) : Prop :=
  let x:=(1-r)/2
  let y:=(1+r)/2
  let b:=1-r^2/2
  Real.sqrt x+Real.sqrt y ≤ (11/50+14/25*x^b)^((2*b)⁻¹)+(11/50+14/25*y^b)^((2*b)⁻¹)

theorem local_sound (l h : ℚ) (hl : 0≤l) (hh : h≤1/2) {r : ℝ}
    (hlr : (l:ℝ)≤r) (hrh : r≤h) (hc : localTest l h) : localClaim r := by
  have hl' : (0:ℝ)≤l := by exact_mod_cast hl
  have hh' : (h:ℝ)≤1/2 := by simpa using (Rat.cast_le (K:=ℝ)).2 hh
  have hlh : l≤h := by exact_mod_cast (hlr.trans hrh)
  have hr0 : 0≤r := hl'.trans hlr
  have h2 := pow_le_pow_left₀ hr0 hrh 2
  have h1 := pow_le_pow_left₀ hl' hlr 2
  have hM : (h:ℝ)^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ (hr0.trans hrh) hh' 2
  let x:=(1-r)/2
  let y:=(1+r)/2
  let b:=1-r^2/2
  let e:=(2*b)⁻¹
  have hX : Holds (pm l h) x := by
    unfold Holds pm; dsimp [x]; push_cast
    exact ⟨by linarith only [hh],by linarith,by linarith⟩
  have hY : Holds (pp l h) y := by
    unfold Holds pp; dsimp [y]; push_cast
    exact ⟨by linarith only [hl],by linarith,by linarith⟩
  have hb : 0<b := by dsimp [b]; linarith
  have hb0 : (0:ℚ)<1-h^2/2 := by
    have h' : (0:ℝ)<1-(h:ℝ)^2/2 := by linarith
    exact_mod_cast h'
  have hb1 : (0:ℚ)<1-l^2/2 := by
    have h' : (0:ℝ)<1-(l:ℝ)^2/2 := by linarith
    exact_mod_cast h'
  have hB : Holds (B l h) b := by
    exact ⟨hb0.le,by push_cast [B]; dsimp [b]; linarith,by push_cast [B]; dsimp [b]; linarith⟩
  have hE : Holds (E l h) e := by
    constructor
    · dsimp [E]; positivity
    constructor
    · dsimp [E,e]; push_cast; rw [one_div]
      apply inv_anti₀ (by positivity)
      dsimp [b]; linarith
    · dsimp [E,e]; push_cast; rw [one_div]
      apply inv_anti₀
      · have : (0:ℝ)<1-(h:ℝ)^2/2 := by linarith
        positivity
      · dsimp [b]; linarith
  have step {X w} (hw : Holds X w) (h0 : 0<w) (hup : w≤1) :
      Holds (weighted X (B l h) (E l h)) ((11/50+14/25*w^b)^e) := by
    have hP := holdsPow hw hB h0 hup
    have hA:=holdsPlus (holdsK (11/50) (by norm_num)) (holdsTimes (holdsK (14/25) (by norm_num)) hP)
    push_cast at hA
    have hp0:=Real.rpow_nonneg h0.le b
    have hp1:=Real.rpow_le_one h0.le hup hb.le
    apply holdsPow hA hE <;> linarith
  have hX' := step hX (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  have hY' := step hY (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  have cert : (root (pm l h)).hi+(root (pp l h)).hi ≤
      (weighted (pm l h) (B l h) (E l h)).lo+(weighted (pp l h) (B l h) (E l h)).lo :=
    of_decide_eq_true hc
  have cert' : ((root (pm l h)).hi:ℝ)+(root (pp l h)).hi ≤
      ((weighted (pm l h) (B l h) (E l h)).lo:ℝ)+(weighted (pp l h) (B l h) (E l h)).lo := by exact_mod_cast cert
  exact (add_le_add (holdsRoot hX).2.2 (holdsRoot hY).2.2).trans (cert'.trans (add_le_add hX'.2.1 hY'.2.1))

def localAll : ℕ → ℚ → ℚ → Bool
  | 0,l,h => localTest l h
  | k+1,l,h => localTest l h || (localAll k l ((l+h)/2) && localAll k ((l+h)/2) h)

theorem localAll_sound (k : ℕ) (l h : ℚ) (hl : 0≤l) (hh : h≤1/2) {r : ℝ}
    (hlr : (l:ℝ)≤r) (hrh : r≤h) (hc : localAll k l h) : localClaim r := by
  induction k generalizing l h with
  | zero => exact local_sound l h hl hh hlr hrh hc
  | succ k ih =>
    simp only [localAll,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with h0 | ⟨h0,h1⟩
    · exact local_sound l h hl hh hlr hrh h0
    · have hls : l≤h := by exact_mod_cast (hlr.trans hrh)
      by_cases hm : r≤((l+h)/2:ℚ)
      · exact ih _ _ hl (by linarith) hlr hm h0
      · exact ih _ _ (by linarith) hh (le_of_not_ge hm) hrh h1

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar
open Tile

def srcB (l h : ℚ) : I := ⟨1-3*h^2,1-3*l^2⟩
def srcE (l h : ℚ) : I := ⟨1/(4*(1-3*l^2)),1/(4*(1-3*h^2))⟩
def srcY (l h : ℚ) : I := times (K (1/2)) (plus (K 1) (powI (K (1/19)) (srcB l h)))
def srcRoot (l h : ℚ) := powI (srcY l h) (srcE l h)
noncomputable def src (r : ℝ) :=
  let b:=1-3*r^2
  (((1+9/10:ℝ)^b+(1-9/10:ℝ)^b)/2)^((-2)/b)

theorem src_sound (l h : ℚ) (hl : 0≤l) (hh : h≤1/2) {r : ℝ}
    (hlr : (l:ℝ)≤r) (hrh : r≤h) (hq : 0<(srcRoot l h).lo) :
    src r ≤ ((100/361/(srcRoot l h).lo^8:ℚ):ℝ) := by
  have hl' : (0:ℝ)≤l := by exact_mod_cast hl
  have hh' : (h:ℝ)≤1/2 := by simpa using (Rat.cast_le (K:=ℝ)).2 hh
  have hr0 := hl'.trans hlr
  have h2 := pow_le_pow_left₀ hr0 hrh 2
  have h1 := pow_le_pow_left₀ hl' hlr 2
  have hM : (h:ℝ)^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ (hr0.trans hrh) hh' 2
  let b:=1-3*r^2
  let y:=(1+(1/19:ℝ)^b)/2
  let e:=1/(4*b)
  have hb : 0<b := by dsimp [b]; linarith
  have hb0 : (0:ℚ)<1-3*h^2 := by
    have h' : (0:ℝ)<1-3*(h:ℝ)^2 := by linarith
    exact_mod_cast h'
  have hb1 : (0:ℚ)<1-3*l^2 := by
    have h' : (0:ℝ)<1-3*(l:ℝ)^2 := by linarith
    exact_mod_cast h'
  have hbI : Holds (srcB l h) b :=
    ⟨hb0.le,by push_cast [srcB]; dsimp [b]; linarith,by push_cast [srcB]; dsimp [b]; linarith⟩
  have heI : Holds (srcE l h) e := by
    constructor
    · dsimp [srcE]; positivity
    constructor
    · dsimp [srcE,e]; push_cast; simp only [one_div]
      apply inv_anti₀ (by positivity)
      dsimp [b]; linarith
    · dsimp [srcE,e]; push_cast; simp only [one_div]
      apply inv_anti₀
      · have : (0:ℝ)<1-3*(h:ℝ)^2 := by linarith
        positivity
      · dsimp [b]; linarith
  have hP := holdsPow (holdsK (1/19) (by norm_num)) hbI (by norm_num) (by norm_num)
  have hY := holdsTimes (holdsK (1/2) (by norm_num)) (holdsPlus (holdsK 1 (by norm_num)) hP)
  push_cast at hY
  have hy : 0<y := by dsimp [y]; positivity
  have hy1 : y≤1 := by dsimp [y]; linarith [Real.rpow_le_one (by norm_num : (0:ℝ)≤1/19) (by norm_num : (1/19:ℝ)≤1) hb.le]
  have hY' : Holds (srcY l h) y := by simpa only [srcY,y,div_eq_inv_mul,mul_one] using hY
  have hT := holdsPow hY' heI hy hy1
  have hroot : ((srcRoot l h).lo:ℝ)≤y^e := hT.2.1
  have hq' : (0:ℝ)<(srcRoot l h).lo := by exact_mod_cast hq
  have h19 : (1-9/10:ℝ)^b = (19/10:ℝ)^b*(1/19:ℝ)^b := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hrewrite : ((1+9/10:ℝ)^b+(1-9/10:ℝ)^b)/2 = (19/10:ℝ)^b*y := by
    rw [h19,show (1+9/10:ℝ)=19/10 by norm_num]; dsimp [y]; ring
  unfold src
  change (((1+9/10:ℝ)^b+(1-9/10:ℝ)^b)/2)^((-2)/b) ≤ _
  rw [hrewrite,Real.mul_rpow (by positivity) hy.le,← Real.rpow_mul (by norm_num : (0:ℝ)≤19/10)]
  have heq : b*((-2)/b)= -2 := by field_simp
  have hye : y^((-2)/b)=((y^e)^8)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy.le,← Real.rpow_neg hy.le]
    congr 1; dsimp [e]; ring
  rw [heq,hye,Real.rpow_neg (by norm_num : (0:ℝ)≤19/10),Real.rpow_two]
  push_cast
  have hpow := pow_le_pow_left₀ hq'.le hroot 8
  have hi := inv_anti₀ (pow_pos hq' 8) hpow
  norm_num at *
  rw [div_eq_mul_inv (100/361)]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar

theorem pair_concave {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Set.Ici 0) F)
    {l h : ℝ} (hl : 0≤l) (hlh : l≤h) (hh : h≤1) :
    F ((1-h)/2)+F ((1+h)/2) ≤ F ((1-l)/2)+F ((1+l)/2) := by
  have hn := hl.trans hlh
  rcases hn.eq_or_lt with he|hp
  · have hl0 : l=0 := by linarith
    rw [← he,hl0]
  let a := (h+l)/(2*h)
  let b := (h-l)/(2*h)
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := div_nonneg (by linarith) (by positivity)
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hx : (1-h)/2 ∈ Set.Ici (0:ℝ) := by apply Set.mem_Ici.mpr; linarith
  have hy : (1+h)/2 ∈ Set.Ici (0:ℝ) := by apply Set.mem_Ici.mpr; linarith
  have h1 := hF.2 hx hy ha hb hab
  have h2 := hF.2 hy hx ha hb hab
  simp only [smul_eq_mul] at h1 h2
  have v1 : a*((1-h)/2)+b*((1+h)/2)=(1-l)/2 := by dsimp [a,b]; field_simp; ring
  have v2 : a*((1+h)/2)+b*((1-h)/2)=(1+l)/2 := by dsimp [a,b]; field_simp; ring
  rw [v1] at h1
  rw [v2] at h2
  linarith only [h1,h2,congrArg (fun z => z*(F ((1-h)/2)+F ((1+h)/2))) hab]

theorem weighted_concave {b e : ℝ} (hb : 0≤b) (hb' : b≤1) (he : 0≤e) (he' : e≤1) :
    ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => (11/50+14/25*x^b)^e) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a c ha hc hac
  have h1 := (Real.concaveOn_rpow hb hb').2 hx hy ha hc hac
  simp only [smul_eq_mul] at h1 ⊢
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  let X:=11/50+14/25*x^b
  let Y:=11/50+14/25*y^b
  have hX : 0≤X := by dsimp [X]; positivity
  have hY : 0≤Y := by dsimp [Y]; positivity
  have h2 := (Real.concaveOn_rpow he he').2 (show X∈Set.Ici 0 from hX) (show Y∈Set.Ici 0 from hY) ha hc hac
  simp only [smul_eq_mul] at h2
  apply h2.trans (Real.rpow_le_rpow (add_nonneg (mul_nonneg ha hX) (mul_nonneg hc hY)) _ he)
  dsimp [X,Y]; linarith

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar

def scan (test : ℚ → ℚ → Bool) (start step : ℚ) : ℕ → Bool
  | 0 => true
  | k+1 => scan test start step k && test (start+k*step) (start+(k+1)*step)

theorem scan_sound (test : ℚ → ℚ → Bool) (P : ℝ → Prop)
    (cert : ∀ l h : ℚ, 0≤l → h≤1/2 → ∀ r : ℝ, (l:ℝ)≤r → r≤h → test l h → P r)
    (start step : ℚ) (k : ℕ) (hstep : 0<step) (hstart : 0≤ start)
    (hend : start+k*step≤1/2) (hc : scan test start step k) {r : ℝ}
    (hr : (start:ℝ)≤r) (hr' : r<((start+k*step:ℚ):ℝ)) : P r := by
  induction k with
  | zero => simp at hr'; linarith
  | succ k ih =>
    simp only [scan,Bool.and_eq_true] at hc
    push_cast at hr' hend
    have hk : (0:ℚ)≤k := by positivity
    by_cases h : r<((start+k*step:ℚ):ℝ)
    · apply ih _ hc.1 h
      nlinarith
    · apply cert _ _ (by positivity) hend r (le_of_not_gt h) _ hc.2
      push_cast; linarith

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar

def fastTest (l h : ℚ) : Bool :=
  let b:=B l h
  let e:=E l h
  decide ((root (pm l l)).hi+(root (pp l l)).hi≤
    (weighted (pm h h) b e).lo+(weighted (pp h h) b e).lo)

theorem fast_sound (l h : ℚ) (hl : 0≤l) (hh : h≤1/2) {r : ℝ}
    (hlr : (l:ℝ)≤r) (hrh : r≤h) (hc : fastTest l h) : localClaim r := by
  have hl' : (0:ℝ)≤l := by exact_mod_cast hl
  have hh' : (h:ℝ)≤1/2 := by simpa using (Rat.cast_le (K:=ℝ)).2 hh
  have hlh : l≤h := by exact_mod_cast (hlr.trans hrh)
  have hr0 : 0≤r := hl'.trans hlr
  have h2 := pow_le_pow_left₀ hr0 hrh 2
  have h1 := pow_le_pow_left₀ hl' hlr 2
  have hM : (h:ℝ)^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ (hr0.trans hrh) hh' 2
  let x:=(1-(h:ℝ))/2
  let y:=(1+(h:ℝ))/2
  let b:=1-r^2/2
  let e:=(2*b)⁻¹
  have hX : Holds (pm h h) x := by
    unfold Holds pm; dsimp [x]; push_cast
    exact ⟨by linarith only [hh],by linarith,by linarith⟩
  have hY : Holds (pp h h) y := by
    unfold Holds pp; dsimp [y]; push_cast
    exact ⟨by linarith only [hl,hlh],by linarith,by linarith⟩
  have hb : 0<b := by dsimp [b]; linarith
  have hb0 : (0:ℚ)<1-h^2/2 := by
    have h' : (0:ℝ)<1-(h:ℝ)^2/2 := by linarith
    exact_mod_cast h'
  have hb1 : (0:ℚ)<1-l^2/2 := by
    have h' : (0:ℝ)<1-(l:ℝ)^2/2 := by linarith
    exact_mod_cast h'
  have hB : Holds (B l h) b := by
    exact ⟨hb0.le,by push_cast [B]; dsimp [b]; linarith,by push_cast [B]; dsimp [b]; linarith⟩
  have hE : Holds (E l h) e := by
    constructor
    · dsimp [E]; positivity
    constructor
    · dsimp [E,e]; push_cast; rw [one_div]
      apply inv_anti₀ (by positivity)
      dsimp [b]; linarith
    · dsimp [E,e]; push_cast; rw [one_div]
      apply inv_anti₀
      · have : (0:ℝ)<1-(h:ℝ)^2/2 := by linarith
        positivity
      · dsimp [b]; linarith
  have step {X w} (hw : Holds X w) (h0 : 0<w) (hup : w≤1) :
      Holds (weighted X (B l h) (E l h)) ((11/50+14/25*w^b)^e) := by
    have hP := holdsPow hw hB h0 hup
    have hA:=holdsPlus (holdsK (11/50) (by norm_num)) (holdsTimes (holdsK (14/25) (by norm_num)) hP)
    push_cast at hA
    have hp0:=Real.rpow_nonneg h0.le b
    have hp1:=Real.rpow_le_one h0.le hup hb.le
    apply holdsPow hA hE <;> linarith
  have hX' := step hX (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  have hY' := step hY (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  have cert : (root (pm l l)).hi+(root (pp l l)).hi ≤
      (weighted (pm h h) (B l h) (E l h)).lo+(weighted (pp h h) (B l h) (E l h)).lo :=
    of_decide_eq_true hc
  have cert' : ((root (pm l l)).hi:ℝ)+(root (pp l l)).hi ≤
      ((weighted (pm h h) (B l h) (E l h)).lo:ℝ)+(weighted (pp h h) (B l h) (E l h)).lo := by exact_mod_cast cert
  have hLx : Holds (pm l l) ((1-(l:ℝ))/2) := by
    unfold Holds pm; push_cast
    exact ⟨by linarith only [hlh,hh],le_rfl,le_rfl⟩
  have hLy : Holds (pp l l) ((1+(l:ℝ))/2) := by
    unfold Holds pp; push_cast
    exact ⟨by linarith only [hl],le_rfl,le_rfl⟩
  have h1' := pair_concave Real.strictConcaveOn_sqrt.concaveOn hl' hlr (by linarith : r≤1)
  have he0 : 0≤e := by dsimp [e]; positivity
  have he1 : e≤1 := by dsimp [e]; rw [inv_le_one₀ (by positivity)]; dsimp [b]; linarith
  have hb' : b≤1 := by dsimp [b]; nlinarith [sq_nonneg r]
  have h2' := pair_concave (weighted_concave hb.le hb' he0 he1) hr0 hrh (by linarith : (h:ℝ)≤1)
  exact h1'.trans ((add_le_add (holdsRoot hLx).2.2 (holdsRoot hLy).2.2).trans
    (cert'.trans ((add_le_add hX'.2.1 hY'.2.1).trans h2')))

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar
open Tile

def fastRef (l : ℚ) : ℚ :=
  ((root (K (1-l))).hi+(root (K (1+l))).hi)/2

def firstFloor (r : Row) (l h : ℚ) := min (r.q*l^2+r.k*l) (r.q*h^2+r.k*h)
def restFloor (r : Row) (h : ℚ) : ℚ :=
  min (min 0 (r.l:ℚ)) (min (r.p*h^4+r.j*h^2+r.l) (r.q*h^6+r.k*h^3))
def totalFloor (r : Row) (l h : ℚ) : ℚ :=
  let t:=restFloor r h
  let o:=firstFloor r l h
  min t ((77*o+23*t)/100)

def farTest (row : Row) (l h : ℚ) : Bool :=
  let q:=(srcRoot l h).lo
  decide (0<q ∧ 0≤row.eta ∧ 10^8*fastRef l ≤ row.base+totalFloor row l h-row.eta*(100/361/q^8-1))

noncomputable def farClaim (row : Row) (l h : ℚ) (r : ℝ) : Prop :=
  10^8*((Real.sqrt (1-r)+Real.sqrt (1+r))/2) ≤ row.base+(totalFloor row l h:ℝ)-row.eta*(src r-1)

theorem ref_sound (l : ℚ) (hl : 0≤l) {r : ℝ} (hlr : (l:ℝ)≤r) (hr : r≤1) :
    (Real.sqrt (1-r)+Real.sqrt (1+r))/2 ≤ fastRef l := by
  have hl' : (0:ℝ)≤l := by exact_mod_cast hl
  have hl1 : l≤1 := by exact_mod_cast (hlr.trans hr)
  have h1 := holdsRoot (holdsK (1-l) (by linarith))
  have h2 := holdsRoot (holdsK (1+l) (by linarith))
  have hR : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => Real.sqrt (2*x)) := by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy a b ha hb hab
    have hc:=Real.strictConcaveOn_sqrt.concaveOn.2 (show 2*x∈Set.Ici 0 from mul_nonneg (by norm_num : (0:ℝ)≤2) hx)
      (show 2*y∈Set.Ici 0 from mul_nonneg (by norm_num : (0:ℝ)≤2) hy) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    convert hc using 2 <;> ring
  have hc:=pair_concave hR hl' hlr hr
  ring_nf at hc
  unfold fastRef; push_cast
  have hx:=h1.2.2; have hy:=h2.2.2
  push_cast at hx hy; linarith

theorem far_sound (row : Row) (l h : ℚ) (hl : 0≤l) (hh : h≤1/2) {r : ℝ}
    (hlr : (l:ℝ)≤r) (hrh : r≤h) (hc : farTest row l h) : farClaim row l h r := by
  have htest : 0<(srcRoot l h).lo ∧ 0≤row.eta ∧ 10^8*fastRef l ≤
      row.base+totalFloor row l h-row.eta*(100/361/(srcRoot l h).lo^8-1) := of_decide_eq_true hc
  have hh' : (h:ℝ)≤1/2 := by simpa using (Rat.cast_le (K:=ℝ)).2 hh
  have hsource:=src_sound l h hl hh hlr hrh htest.1
  have href:=ref_sound l hl hlr (by linarith)
  have h_num := (Rat.cast_le (K:=ℝ)).2 htest.2.2
  have h_eta : (0:ℝ)≤row.eta := by exact_mod_cast htest.2.1
  push_cast at h_num hsource
  unfold farClaim
  nlinarith only [href,h_num,mul_nonneg h_eta (sub_nonneg.mpr hsource)]

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Scalar.Data
open Tile
def fastRef (l : ℚ) : ℚ :=
  ((root (K (1-l))).hi+(root (K (1+l))).hi)/2

def firstFloor (r : Row) (l h : ℚ) := min (r.q*l^2+r.k*l) (r.q*h^2+r.k*h)
def restFloor (r : Row) (h : ℚ) : ℚ :=
  min (min 0 (r.l:ℚ)) (min (r.p*h^4+r.j*h^2+r.l) (r.q*h^6+r.k*h^3))
def totalFloor (r : Row) (l h : ℚ) : ℚ :=
  let t:=restFloor r h
  let o:=firstFloor r l h
  min t ((77*o+23*t)/100)

def farTest (row : Row) (l h : ℚ) : Bool :=
  let q:=(srcRoot l h).lo
  decide (0<q ∧ 0≤row.eta ∧ 10^8*fastRef l ≤ row.base+totalFloor row l h-row.eta*(100/361/q^8-1))

def fastTest (l h : ℚ) : Bool :=
  let b:=B l h
  let e:=E l h
  decide ((root (pm l l)).hi+(root (pp l l)).hi≤
    (weighted (pm h h) b e).lo+(weighted (pp h h) b e).lo)

def scan (test : ℚ → ℚ → Bool) (start step : ℚ) : ℕ → Bool
  | 0 => true
  | k+1 => scan test start step k && test (start+k*step) (start+(k+1)*step)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem loc0 : scan fastTest (1/16) (7/8192) 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem loc1 : scan fastTest (85/1024) (7/4096) 56 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem loc2 : scan fastTest (183/1024) (7/2048) 66 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem loc3 : scan fastTest (207/512) (7/4096) 42 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem loc4 : scan fastTest (975/2048) (7/8192) 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem locEnd : fastTest (1/2) (1/2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far0 : scan (farTest row2) (1/16) (7/4096) 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far1 : scan (farTest row2) (71/1024) (7/2048) 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far2 : scan (farTest row2) (99/1024) (7/1024) 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far3 : scan (farTest row2) (67/512) (7/2048) 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far4 : scan (farTest row2) (331/2048) (7/4096) 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far5 : scan (farTest row6) (169/1024) (7/2048) 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far6 : scan (farTest row6) (183/1024) (7/1024) 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far7 : scan (farTest row6) (29/128) (7/512) 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far8 : scan (farTest row6) (165/512) (7/1024) 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far9 : scan (farTest row6) (93/256) (7/2048) 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far10 : scan (farTest row11) (393/1024) (7/2048) 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far11 : scan (farTest row11) (121/256) (7/4096) 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far12 : scan (farTest row11) (505/1024) (7/8192) 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem far13 : scan (farTest row11) (2041/4096) (7/16384) 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem farEnd : farTest row11 (1/2) (1/2) = true := by decide +kernel

end YuHalfStability.Scalar.Data
end

section
namespace YuHalfStability.Scalar
open Tile

theorem scan_eq_data (test : ℚ → ℚ → Bool) (start step : ℚ) (k : ℕ) :
    scan test start step k=Data.scan test start step k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [scan, Data.scan,ih]

def chosen (row : Row) : Prop := row=row2 ∨ row=row6 ∨ row=row11
noncomputable def farExists (r : ℝ) : Prop :=
  ∃ row : Row, chosen row ∧ ∃ l h : ℚ, 0≤l ∧ h≤1/2 ∧ (l:ℝ)≤r ∧ r≤h ∧ farClaim row l h r

private theorem local_seg (a b : ℚ) (k : ℕ) (hb : 0<b) (ha : 0≤a) (hh : a+k*b≤1/2)
    (hc : Data.scan Data.fastTest a b k) {r : ℝ} (hl : (a:ℝ)≤r) (hu : r<((a+k*b:ℚ):ℝ)) :
    localClaim r := by
  apply scan_sound fastTest localClaim (fun l h hl' hh' r => fast_sound l h hl' hh' (r:=r)) a b k hb ha hh _ hl hu
  rw [scan_eq_data]
  exact hc

private theorem far_seg (row : Row) (hrw : chosen row) (a b : ℚ) (k : ℕ) (hb : 0<b)
    (ha : 0≤a) (hh : a+k*b≤1/2) (hc : Data.scan (Data.farTest row) a b k)
    {r : ℝ} (hl : (a:ℝ)≤r) (hu : r<((a+k*b:ℚ):ℝ)) : farExists r := by
  apply scan_sound (farTest row) farExists _ a b k hb ha hh _ hl hu
  · intro l h h0 h1 t hl' ht' hc'
    exact ⟨row,hrw,l,h,h0,h1,hl',ht',far_sound row l h h0 h1 hl' ht' hc'⟩
  · rw [scan_eq_data]; exact hc

theorem loc_whole {r : ℝ} (hr : 1/16≤r) (hr' : r≤1/2) : localClaim r := by
  have ha := hr
  by_cases hu0 : r<85/1024
  · apply local_seg (1/16) (7/8192) 24 (by norm_num) (by norm_num) (by norm_num) Data.loc0
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu1 : r<183/1024
  · apply local_seg (85/1024) (7/4096) 56 (by norm_num) (by norm_num) (by norm_num) Data.loc1
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu2 : r<207/512
  · apply local_seg (183/1024) (7/2048) 66 (by norm_num) (by norm_num) (by norm_num) Data.loc2
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu3 : r<975/2048
  · apply local_seg (207/512) (7/4096) 42 (by norm_num) (by norm_num) (by norm_num) Data.loc3
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu4 : r<1/2
  · apply local_seg (975/2048) (7/8192) 28 (by norm_num) (by norm_num) (by norm_num) Data.loc4
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  have he : r=1/2 := by linarith
  subst r
  exact fast_sound (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Data.locEnd

theorem far_whole {r : ℝ} (hr : 1/16≤r) (hr' : r≤1/2) : farExists r := by
  have ha := hr
  by_cases hu0 : r<71/1024
  · apply far_seg row2 (by exact Or.inl rfl) (1/16) (7/4096) 4 (by norm_num) (by norm_num) (by norm_num) Data.far0
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu1 : r<99/1024
  · apply far_seg row2 (by exact Or.inl rfl) (71/1024) (7/2048) 8 (by norm_num) (by norm_num) (by norm_num) Data.far1
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu2 : r<67/512
  · apply far_seg row2 (by exact Or.inl rfl) (99/1024) (7/1024) 5 (by norm_num) (by norm_num) (by norm_num) Data.far2
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu3 : r<331/2048
  · apply far_seg row2 (by exact Or.inl rfl) (67/512) (7/2048) 9 (by norm_num) (by norm_num) (by norm_num) Data.far3
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu4 : r<169/1024
  · apply far_seg row2 (by exact Or.inl rfl) (331/2048) (7/4096) 2 (by norm_num) (by norm_num) (by norm_num) Data.far4
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu5 : r<183/1024
  · apply far_seg row6 (by exact Or.inr (Or.inl rfl)) (169/1024) (7/2048) 4 (by norm_num) (by norm_num) (by norm_num) Data.far5
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu6 : r<29/128
  · apply far_seg row6 (by exact Or.inr (Or.inl rfl)) (183/1024) (7/1024) 7 (by norm_num) (by norm_num) (by norm_num) Data.far6
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu7 : r<165/512
  · apply far_seg row6 (by exact Or.inr (Or.inl rfl)) (29/128) (7/512) 7 (by norm_num) (by norm_num) (by norm_num) Data.far7
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu8 : r<93/256
  · apply far_seg row6 (by exact Or.inr (Or.inl rfl)) (165/512) (7/1024) 6 (by norm_num) (by norm_num) (by norm_num) Data.far8
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu9 : r<393/1024
  · apply far_seg row6 (by exact Or.inr (Or.inl rfl)) (93/256) (7/2048) 6 (by norm_num) (by norm_num) (by norm_num) Data.far9
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu10 : r<121/256
  · apply far_seg row11 (by exact Or.inr (Or.inr rfl)) (393/1024) (7/2048) 26 (by norm_num) (by norm_num) (by norm_num) Data.far10
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu11 : r<505/1024
  · apply far_seg row11 (by exact Or.inr (Or.inr rfl)) (121/256) (7/4096) 12 (by norm_num) (by norm_num) (by norm_num) Data.far11
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu12 : r<2041/4096
  · apply far_seg row11 (by exact Or.inr (Or.inr rfl)) (505/1024) (7/8192) 6 (by norm_num) (by norm_num) (by norm_num) Data.far12
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  by_cases hu13 : r<1/2
  · apply far_seg row11 (by exact Or.inr (Or.inr rfl)) (2041/4096) (7/16384) 4 (by norm_num) (by norm_num) (by norm_num) Data.far13
    · norm_num at * <;> linarith
    · norm_num at * <;> linarith
  have he : r=1/2 := by linarith
  subst r
  exact ⟨row11,Or.inr (Or.inr rfl),1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num,
    far_sound row11 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Data.farEnd⟩

end YuHalfStability.Scalar
end

section
namespace YuHalfStability.Tile

noncomputable def dual (r : Row) (c d u v : ℝ) : Prop :=
  let e := (u+v)/2
  let o := (u-v)/2
  let F := (1/((1+9/10*u)^2)+1/((1+9/10*v)^2))/2-1+2*(9/10)*e
  (r.base+r.a*e+r.b*c+r.p*e^2+r.q*o^2+r.j*c*e+r.k*d*o+r.l*c^2)/10^8 ≤
    (Real.sqrt (1+u)+Real.sqrt (1+v))/2+r.eta/10^8*F

theorem dual_of_tile (r : Row) (c d : ℤ)
    (h : ∀ {t s : ℝ}, t ∈ Set.Icc 0 1 → s ∈ Set.Icc 0 1 → 0 ≤ mainReal r c d 1 t s)
    {u v : ℝ} (hu : u ∈ Set.Icc (-1) 1) (hv : v ∈ Set.Icc (-1) 1) :
    dual r c d u v := by
  let t:=Real.sqrt ((1+u)/2)
  let s:=Real.sqrt ((1+v)/2)
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have hs0 : 0≤ s := Real.sqrt_nonneg _
  have ht2 : t^2=(1+u)/2 := Real.sq_sqrt (by linarith [hu.1])
  have hs2 : s^2=(1+v)/2 := Real.sq_sqrt (by linarith [hv.1])
  have ht1 : t≤1 := by nlinarith [hu.2]
  have hs1 : s≤1 := by nlinarith [hv.2]
  have ht := h (t:=t) (s:=s) ⟨ht0,ht1⟩ ⟨hs0,hs1⟩
  have htu : u=2*t^2-1 := by linarith
  have hsv : v=2*s^2-1 := by linarith
  have hsu : Real.sqrt (1+u)=Real.sqrt 2*t := by
    rw [show 1+u=2*t^2 by linarith,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq ht0]
  have hsv' : Real.sqrt (1+v)=Real.sqrt 2*s := by
    rw [show 1+v=2*s^2 by linarith,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq hs0]
  have hsqrt : (70710678118:ℝ)/10^11 ≤ Real.sqrt 2/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  let e:=t^2+s^2-1
  let o:=t^2-s^2
  let A:=1+18*t^2
  let B:=1+18*s^2
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have he : (u+v)/2=e := by dsimp [e]; linarith
  have ho : (u-v)/2=o := by dsimp [o]; linarith
  have hA' : 1+9/10*u=A/10 := by dsimp [A]; linarith
  have hB' : 1+9/10*v=B/10 := by dsimp [B]; linarith
  let P:ℝ := r.base+r.a*e+r.b*c+r.p*e^2+r.q*o^2+r.j*c*e+r.k*d*o+r.l*(c:ℝ)^2
  let M:ℝ := 353553390590*(t+s)+9000*r.eta*e-5000*(r.eta+P)
  have cleared : 0 ≤ M*A^2*B^2+250000*r.eta*(A^2+B^2) := by
    suffices heq : mainReal r c d 1 t s=M*A^2*B^2+250000*r.eta*(A^2+B^2) by rwa [← heq]
    unfold mainReal
    dsimp only [M,P,e,o,A,B]
    ring
  unfold dual
  simp only [he,ho,hA',hB',hsu,hsv']
  change P/10^8 ≤ _ 
  calc _ ≤ (70710678118:ℝ)/10^11*(t+s)+(r.eta:ℝ)/10^8*((1/(A/10)^2+1/(B/10)^2)/2-1+2*(9/10)*e) := by
         field_simp [ne_of_gt hA,ne_of_gt hB]
         dsimp [M] at cleared
         nlinarith only [cleared]
       _ ≤ _ := by
         have hz:=mul_le_mul_of_nonneg_right hsqrt (add_nonneg ht0 hs0)
         linarith

theorem dual_swap (r : Row) (c d u v : ℝ) (h : dual r c d u v) : dual r c (-d) v u := by
  unfold dual at *
  convert h using 1 <;> ring

end YuHalfStability.Tile
end

section
open OMA.S_arxiv_2410_10147
open private T avg fhat bit chi_singleton avg_const avg_const_mul avg_add avg_sub avg_mono
  avg_succ T_succ_cons T_const_mul T_add kernel from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability

private noncomputable def nearTerm (b e t δ : ℝ) := (δ+(1-2*δ)*t^b)^e

private theorem delta_term {b e t δ : ℝ} (hb : 0<b) (he : 0≤e) (he' : e≤1) (ht : 0<t)
    (hδ : 0≤δ) (hδ' : δ≤11/50) :
    (1-δ*(50/11))*nearTerm b e t 0+δ*(50/11)*nearTerm b e t (11/50) ≤ nearTerm b e t δ := by
  let w:=δ*(50/11)
  let y:=11/50+(1-2*(11/50))*t^b
  have hw : 0≤w := by dsimp [w]; positivity
  have hw' : 0≤1-w := by dsimp [w]; linarith
  have hy : 0≤y := by dsimp [y]; norm_num; positivity
  have hv := (Real.concaveOn_rpow he he').2
    (show t^b ∈ Set.Ici 0 from Real.rpow_nonneg ht.le b) (show y∈Set.Ici 0 from hy)
    hw' hw (show 1-w+w=1 by ring)
  simp only [smul_eq_mul] at hv
  unfold nearTerm
  simp only [mul_zero,sub_zero,one_mul,zero_add]
  have hh : (1-w)*t^b+w*y=δ+(1-2*δ)*t^b := by dsimp [w,y]; ring
  rwa [hh] at hv

theorem dictator_delta {r δ : ℝ} (hr : 0<r) (hr' : r≤1/2) (hδ : 0≤δ) (hδ' : δ≤11/50)
    (hc : Scalar.localClaim r) :
    let b:=1-r^2/2
    let e:=(2*b)⁻¹
    let x:=(1-r)/2
    let y:=(1+r)/2
    Real.sqrt x+Real.sqrt y ≤ (δ+(1-2*δ)*x^b)^e+(δ+(1-2*δ)*y^b)^e := by
  intro b e x y
  have h2 := pow_le_pow_left₀ hr.le hr' 2
  have hb : 0<b := by dsimp [b]; linarith
  have he : 0≤e := by dsimp [e]; positivity
  have he' : e≤1 := by dsimp [e]; rw [inv_le_one₀ (by positivity)]; dsimp [b]; linarith
  have hx : 0<x := by dsimp [x]; linarith
  have hy : 0<y := by dsimp [y]; linarith
  have h0 (t : ℝ) (ht : 0<t) : nearTerm b e t 0=Real.sqrt t := by
    simp [nearTerm,← Real.rpow_mul ht.le,Real.sqrt_eq_rpow,e]
    congr 1; field_simp
  have h1:=delta_term hb he he' hx hδ hδ'
  have h2':=delta_term hb he he' hy hδ hδ'
  rw [h0 x hx] at h1
  rw [h0 y hy] at h2'
  change Real.sqrt x+Real.sqrt y ≤ (11/50+14/25*x^b)^e+(11/50+14/25*y^b)^e at hc
  have hc' : Real.sqrt x+Real.sqrt y ≤ nearTerm b e x (11/50)+nearTerm b e y (11/50) := by
    simpa only [nearTerm,show (1-2*(11/50):ℝ)=14/25 by norm_num] using hc
  apply (show Real.sqrt x+Real.sqrt y ≤ nearTerm b e x δ+nearTerm b e y δ from ?_)
  nlinarith only [h1,h2',mul_nonneg hδ (sub_nonneg.mpr hc')]

theorem near_sections {n : ℕ} {r δ : ℝ} (hr : 0<r) (hr' : r≤1/2) (hδ : 0≤δ)
    (hδ' : δ≤11/50) (hc : Scalar.localClaim r) (a b : Cube n → ℝ)
    (ha : ∀ x, a x=0 ∨ a x=1) (hb : ∀ x, b x=0 ∨ b x=1)
    (hma : avg a=1-δ) (hmb : avg b=δ) :
    Real.sqrt ((1-r)/2)+Real.sqrt ((1+r)/2) ≤
      avg (fun x => Real.sqrt (T r (fun y => (1-r)/2*a y+(1+r)/2*b y) x))+
      avg (fun x => Real.sqrt (T r (fun y => (1+r)/2*a y+(1-r)/2*b y) x)) := by
  have h1:=dictator_section_bound hr hr' (by linarith : 0<(1-r)/2) (by linarith) hδ (by linarith) a b ha hb hma hmb
  have h2:=dictator_section_bound hr hr' (by linarith : 0<(1+r)/2) (by linarith) hδ (by linarith) a b ha hb hma hmb
  rw [show 1-(1-r)/2=(1+r)/2 by ring] at h1
  rw [show 1-(1+r)/2=(1-r)/2 by ring] at h2
  exact (dictator_delta hr hr' hδ hδ' hc).trans (add_le_add h1 h2)

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open private avg fhat chi parseval avg_const from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability.Scalar
open Tile

noncomputable def eig (row : Row) (r : ℝ) (k : ℕ) :=
  if Even k then row.p*(r^k)^2+row.j*r^k+row.l else row.q*(r^k)^2+row.k*r^k

private theorem quad_bound (a b c l h x : ℝ) (ha : a≤0) (hl : l≤x) (hh : x≤h) :
    min (a*l^2+b*l+c) (a*h^2+b*h+c) ≤ a*x^2+b*x+c := by
  by_cases hd : 0≤a*(x+l)+b
  · apply (min_le_left ..).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hd]
  · have hd' : a*(x+h)+b≤0 := by nlinarith only [le_of_not_ge hd,mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr (hl.trans hh))]
    apply (min_le_right ..).trans
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) hd']

private theorem eig_one (row : Row) (hq : row.q≤0) (l h : ℚ) {r : ℝ} (hl : (l:ℝ)≤r) (hh : r≤h) :
    (firstFloor row l h:ℝ) ≤ eig row r 1 := by
  have hqr : (row.q:ℝ)≤0 := by exact_mod_cast hq
  have he:=quad_bound row.q row.k 0 l h r hqr hl hh
  simpa [firstFloor,eig] using he

private theorem eig_rest (row : Row) (hp : row.p≤0) (hq : row.q≤0) (l h : ℚ) {r : ℝ}
    (hr : 0≤r) (hh : r≤h) (hh' : (h:ℝ)≤1) (k : ℕ) (hk : 2≤k) :
    (restFloor row h:ℝ) ≤ eig row r k := by
  have hpr : (row.p:ℝ)≤0 := by exact_mod_cast hp
  have hqr : (row.q:ℝ)≤0 := by exact_mod_cast hq
  have hx : 0≤r^k := pow_nonneg hr _
  have hr' := hh.trans hh'
  unfold restFloor eig; push_cast
  split_ifs with he
  · have hk' := (pow_le_pow_of_le_one hr hr' hk).trans (pow_le_pow_left₀ hr hh 2)
    have hw:=quad_bound row.p row.j row.l 0 ((h:ℝ)^2) (r^k) hpr hx hk'
    apply le_trans _ hw
    simp only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_add,add_zero,← pow_mul]
    norm_num

  · have hk3 : 3≤k := by by_contra! hkl; exact he ((show k=2 by omega) ▸ (by decide : Even 2))
    have hk' := (pow_le_pow_of_le_one hr hr' hk3).trans (pow_le_pow_left₀ hr hh 3)
    have hw:=quad_bound row.q row.k 0 0 ((h:ℝ)^3) (r^k) hqr hx hk'
    simp only [add_zero] at hw
    apply le_trans _ hw
    simp only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_add,add_zero,← pow_mul]
    norm_num


theorem spectral_floor {ι : Type*} [Fintype ι] (k : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i, 0≤w i) (hw0 : ∀ i, k i=0 → w i=0) (hs : ∑ i,w i=1)
    (h1 : ∑ i,(if k i=1 then w i else 0)≤77/100)
    (row : Row) (hp : row.p≤0) (hq : row.q≤0) (l h : ℚ) {r : ℝ}
    (hr : 0≤r) (hl : (l:ℝ)≤r) (hh : r≤h) (hh' : (h:ℝ)≤1) :
    (totalFloor row l h:ℝ) ≤ ∑ i,eig row r (k i)*w i := by
  let W:=∑ i,(if k i=1 then w i else 0)
  let o:ℝ:=firstFloor row l h
  let t:ℝ:=restFloor row h
  have hmono : ∀ i, t*w i+(o-t)*(if k i=1 then w i else 0) ≤ eig row r (k i)*w i := by
    intro i
    by_cases hz : k i=0
    · simp [hw0 i hz]
    by_cases hI : k i=1
    · simp only [hI,if_true]
      have he:=mul_le_mul_of_nonneg_right (eig_one row hq l h hl hh) (hw i)
      dsimp [o]; linarith
    · simp only [if_neg hI,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (eig_rest row hp hq l h hr hh hh' _ (by omega)) (hw i)
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) fun i _ => hmono i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,mul_one] at hsum
  change t+(o-t)*W ≤ _ at hsum
  apply le_trans _ hsum
  unfold totalFloor; push_cast
  change min t ((77*o+23*t)/100) ≤ _
  have hw' : 0≤W := Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw]
  change W≤77/100 at h1
  by_cases ho : t≤o
  · exact (min_le_left ..).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ho) hw'])
  · exact (min_le_right ..).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ho)) (sub_nonneg.mpr h1)])

end YuHalfStability.Scalar
end

section
open OMA.S_arxiv_2410_10147
open private T avg fhat avg_const avg_const_mul avg_add avg_sub avg_mono avg_T
  kernel kernel_nonneg sum_kernel_eq_one from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability
open Tile

def validRow (w : Row) : Prop := ∀ {g h u v : ℝ}, (g= -1 ∨ g=1) → (h= -1 ∨ h=1) →
  u ∈ Set.Icc (-1) 1 → v ∈ Set.Icc (-1) 1 → dual w ((g+h)/2) ((g-h)/2) u v

theorem row_valid (w : Row) (hw : w=row2 ∨ w=row6 ∨ w=row11) : validRow w := by
  have h (r : Row)
      (hm : ∀ {t s : ℝ}, t∈Set.Icc 0 1 → s∈Set.Icc 0 1 → 0≤ mainReal r (-1:ℤ) (0:ℤ) 1 t s)
      (hz : ∀ {t s : ℝ}, t∈Set.Icc 0 1 → s∈Set.Icc 0 1 → 0≤ mainReal r (0:ℤ) (-1:ℤ) 1 t s)
      (hp : ∀ {t s : ℝ}, t∈Set.Icc 0 1 → s∈Set.Icc 0 1 → 0≤ mainReal r (1:ℤ) (0:ℤ) 1 t s) : validRow r := by
    rintro g h u v (rfl|rfl) (rfl|rfl) hu hv
    · simpa only [Int.cast_neg,Int.cast_one,Int.cast_zero] using
        (by convert dual_of_tile r (-1) 0 hm hu hv using 1 <;> norm_num : dual r ((-1+-1)/2) ((-1- -1)/2) u v)
    · convert dual_of_tile r 0 (-1) hz hu hv using 1 <;> norm_num
    · convert dual_swap r 0 (-1) v u (by simpa using dual_of_tile r 0 (-1) hz hv hu) using 1 <;> norm_num
    · convert dual_of_tile r 1 0 hp hu hv using 1 <;> norm_num
  rcases hw with rfl|rfl|rfl
  · intro G H u v; apply h _ row2_mm row2_mp row2_pp
  · intro G H u v; apply h _ row6_mm row6_mp row6_pp
  · intro G H u v; apply h _ row11_mm row11_mp row11_pp

private theorem avg_anti {n : ℕ} (h : Cube n → ℝ) : avg (fun x => h (antipode x))=avg h := by
  let e : Cube n ≃ Cube n :=
    ⟨antipode,antipode,fun x => funext (fun i => by simp [antipode]),fun x => funext (fun i => by simp [antipode])⟩
  unfold avg
  rw [← Equiv.sum_comp e h]
  rfl

private theorem avg_even {n : ℕ} (g : Cube n → ℝ) : avg (component true g)=avg g := by
  have hfun : component true g=fun x => (1/2:ℝ)*(g x+g (antipode x)) := by funext x; simp [component]; ring
  rw [hfun,avg_const_mul,avg_add,avg_anti]; ring

private theorem noiseRange {n : ℕ} (g : Cube n → ℝ) (hg : ∀ y, g y=1 ∨ g y= -1)
    {r : ℝ} (hr : 0≤r) (hr' : r≤1) (x : Cube n) : T r g x∈Set.Icc (-1) 1 := by
  have hk:=sum_kernel_eq_one r x
  have hp := fun y => kernel_nonneg (by linarith : -1≤r) hr' x y
  have h0 := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_right
    (show (-1:ℝ)≤g y by rcases hg y with h|h <;> rw [h] <;> norm_num) (hp y))
  have h1 := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_right
    (show g y≤1 by rcases hg y with h|h <;> rw [h] <;> norm_num) (hp y))
  simpa [T,← Finset.mul_sum,hk] using And.intro h0 h1

theorem averaged_dual {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r≤1/2)
    (w : Row) (hw : validRow w) (heta : 0≤w.eta) (g : Cube n → ℝ)
    (hg : ∀ x, g x=1 ∨ g x= -1) (hm : avg g=0) :
    let c:=component true g
    let d:=component false g
    let e:=component true (T r g)
    let o:=component false (T r g)
    w.base+w.p*avg (fun x => e x^2)+w.q*avg (fun x => o x^2)+w.j*avg (fun x => c x*e x)+
      w.k*avg (fun x => d x*o x)+w.l*avg (fun x => c x^2)-w.eta*(Scalar.src r-1) ≤
      10^8*avg (fun x => Real.sqrt (1+T r g x)) := by
  intro c d e o
  let U:=T r g
  let X:=fun x=>Real.sqrt (1+U x)
  let I:=fun x=>((1+9/10*U x)^2)⁻¹
  have hE : avg e=0 := by dsimp [e]; rw [avg_even,avg_T,hm]
  have hC : avg c=0 := by dsimp [c]; rw [avg_even,hm]
  have hS : avg I≤Scalar.src r := balanced_inverse_moment hr hr' g hg hm
  have hsquare := fun x => noiseRange g hg hr.le (by linarith) x
  have hpt (x : Cube n) :
      (w.base:ℝ)+w.a*e x+w.b*c x+w.p*(e x)^2+w.q*(o x)^2+w.j*(c x*e x)+w.k*(d x*o x)+w.l*(c x)^2 ≤
      10^8*component true X x+w.eta*(component true I x-1+2*(9/10)*e x) := by
    have h := hw (Or.symm (hg x)) (Or.symm (hg (antipode x))) (hsquare x) (hsquare (antipode x))
    unfold dual at h
    simp only [one_div] at h
    dsimp [e,c,d,o,X,I,U,component]
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at *
    linarith only [h]
  have hav:=avg_mono hpt
  simp only [avg_add,avg_sub,avg_const,avg_const_mul,avg_even,hE,hC,mul_zero,add_zero] at hav
  have hp : (0:ℝ)≤w.eta := by exact_mod_cast heta
  change _ ≤ 10^8*avg X
  nlinarith only [hav,mul_nonneg hp (sub_nonneg.mpr hS)]

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open private T avg fhat bit chi_singleton avg_const avg_const_mul avg_add avg_sub avg_nonneg
  avg_succ kernel from OMAReductions.R_arxiv_2410_10147_R1
namespace YuHalfStability

private def reindex {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Cube n) where
  toFun x := fun i=>x (p i)
  invFun x := fun i=>x (p.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private theorem avg_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (f : Cube n → ℝ) :
    avg (fun x => f (reindex p x))=avg f := by unfold avg; rw [Equiv.sum_comp]

private theorem noise_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (r : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    T r (fun y => f (reindex p y)) x = T r f (reindex p x) := by
  have hk (y : Cube n) : kernel r (reindex p x) (reindex p y)=kernel r x y :=
    Equiv.prod_comp p (fun i => if y i=x i then (1+r)/2 else (1-r)/2)
  unfold T
  rw [← Equiv.sum_comp (reindex p) (fun y => f y*kernel r (reindex p x) y)]
  simp_rw [hk]

theorem near_cube {n : ℕ} {r : ℝ} (hr : 0<r) (hr' : r≤1/2) (hc : Scalar.localClaim r)
    (F : Cube (n+1) → ℝ) (hF : ∀ x, F x=0 ∨ F x=1) (hm : avg F=1/2)
    (k : Fin (n+1)) (hfk : 14/25≤|fhat (fun x => 2*F x-1) {k}|) :
    Real.sqrt ((1-r)/2)+Real.sqrt ((1+r)/2) ≤ 2*avg (fun x => Real.sqrt (T r F x)) := by
  let p:=Equiv.swap (0:Fin (n+1)) k
  let f:=fun x=>F (reindex p x)
  let a:=fun x : Cube n => f (Fin.cons true x)
  let b:=fun x : Cube n => f (Fin.cons false x)
  have ha (x) : a x=0 ∨ a x=1 := hF _
  have hb (x) : b x=0 ∨ b x=1 := hF _
  have ha0 : 0≤avg a := avg_nonneg fun x => by rcases ha x with h|h <;> rw [h] <;> norm_num
  have hb0 : 0≤avg b := avg_nonneg fun x => by rcases hb x with h|h <;> rw [h] <;> norm_num
  have hav : avg a+avg b=1 := by
    have h := avg_succ f
    change avg f=(avg a+avg b)/2 at h
    have hm' : avg f=1/2 := (avg_perm p F).trans hm
    linarith
  have hhat : fhat (fun x => 2*F x-1) {k}=avg a-avg b := by
    unfold fhat; simp_rw [chi_singleton]
    rw [← avg_perm p,avg_succ]
    have hpt (x : Cube n) : (reindex p (Fin.cons true x)) k=true := by simp [reindex,p]
    have hpf (x : Cube n) : (reindex p (Fin.cons false x)) k=false := by simp [reindex,p]
    simp only [hpt,hpf,bit,ite_true,ite_false,Bool.false_eq_true,mul_one,mul_neg_one]
    change (avg (fun x => 2*a x-1)+avg (fun x => -(2*b x-1)))/2=_
    have hneg : (fun x => -(2*b x-1))=(fun x => 1-2*b x) := by funext x; ring
    rw [hneg,avg_sub,avg_sub,avg_const_mul,avg_const_mul,avg_const]
    ring
  rw [hhat] at hfk
  have hn : avg (fun x=>Real.sqrt (T r F x))=avg (fun x => Real.sqrt (T r f x)) := by
    rw [← avg_perm p (fun x=>Real.sqrt (T r F x))]
    simp only [f,noise_perm]
  rw [hn,avg_succ]
  simp only [noise_section,Bool.not_true,Bool.not_false,mix]
  change _ ≤ 2*((avg (fun x=>Real.sqrt (T r (fun y=>(1+r)/2*a y+(1-r)/2*b y) x))+
                 avg (fun x=>Real.sqrt (T r (fun y=>(1+r)/2*b y+(1-r)/2*a y) x)))/2)
  by_cases hs : avg b≤avg a
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hfk
    have h:=near_sections hr hr' hb0 (by linarith) hc a b ha hb (by linarith) rfl
    rw [show (fun y => (1+r)/2*b y+(1-r)/2*a y)=(fun y => (1-r)/2*a y+(1+r)/2*b y) from funext (fun _ => add_comm ..)]
    linarith
  · rw [abs_of_nonpos (by linarith)] at hfk
    have h:=near_sections hr hr' ha0 (by linarith) hc b a hb ha (by linarith) rfl
    rw [show (fun y => (1+r)/2*a y+(1-r)/2*b y)=(fun y => (1-r)/2*b y+(1+r)/2*a y) from funext (fun _ => add_comm ..)]
    linarith

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open private T avg fhat chi parseval avg_const from OMAReductions.R_arxiv_2410_10147_R1

namespace YuHalfStability
open Tile Scalar

private theorem levelOne {n : ℕ} (g : Cube n → ℝ) :
    (∑ S : Finset (Fin n),if S.card=1 then (fhat g S)^2 else 0) =
      powerSum (fun i => fhat g {i}) 2 := by
  classical
  have h (S : Finset (Fin n)) :
      (if S.card=1 then (fhat g S)^2 else 0)=∑ i : Fin n, if {i}=S then (fhat g {i})^2 else 0 := by
    by_cases hz : S.card=1
    · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp hz
      simp
    · have hnot (i : Fin n) : {i}≠S := by rintro rfl; simp at hz
      simp [hz,hnot]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [powerSum]

theorem far_cube {n : ℕ} {r : ℝ} (hr : 1/16≤r) (hr' : r≤1/2) (g : Cube n → ℝ)
    (hg : ∀ x, g x=1 ∨ g x= -1) (hm : avg g=0)
    (hc : ∀ i : Fin n, |fhat g {i}|≤14/25) :
    (Real.sqrt (1-r)+Real.sqrt (1+r))/2 ≤ avg (fun x => Real.sqrt (1+T r g x)) := by
  classical
  obtain ⟨row,hw,l,h,hl0,hh0,hlr,hrh,hcert⟩:=far_whole hr hr'
  have hh : (h:ℝ)≤1/2 := by simpa using (Rat.cast_le (K:=ℝ)).2 hh0
  have hr0 : 0<r := by linarith
  have hsign : row.p≤0 ∧ row.q≤0 ∧ 0≤row.eta := by
    rcases hw with rfl|rfl|rfl <;> decide
  let W:=fun S : Finset (Fin n) => (fhat g S)^2
  have hz : ∀ S : Finset (Fin n), S.card=0 → W S=0 := by
    intro S h
    have h' := Finset.card_eq_zero.mp h
    subst S
    simp [W,fhat,chi,hm]
  have hs : ∑ S,W S=1 := by
    change ∑ S,(fhat g S)^2=1
    rw [← parseval]
    have he (x) : (g x)^2=1 := by rcases hg x with h|h <;> rw [h] <;> norm_num
    simp_rw [he,avg_const]
  have h1 : (∑ S : Finset (Fin n),if S.card=1 then W S else 0)≤77/100 := by
    rw [show (∑ S : Finset (Fin n),if S.card=1 then W S else 0)=powerSum (fun i => fhat g {i}) 2 from levelOne g]
    exact first_level_cutoff g (fun x => by rcases hg x with h|h <;> rw [h] <;> norm_num) hc
  have hfloor:=spectral_floor Finset.card W (fun S=>sq_nonneg _) hz hs h1 row hsign.1 hsign.2.1
    l h hr0.le hlr hrh (by linarith)
  let c:=component true g
  let d:=component false g
  let e:=component true (T r g)
  let o:=component false (T r g)
  have heq : row.p*avg (fun x => e x^2)+row.q*avg (fun x => o x^2)+row.j*avg (fun x => c x*e x)+
      row.k*avg (fun x => d x*o x)+row.l*avg (fun x => c x^2) = ∑ S,eig row r S.card*W S := by
    dsimp only [c,d,e,o]
    rw [avg_component_noise_sq,avg_component_noise_sq,avg_component_source_noise,avg_component_source_noise]
    simp only [sq,avg_component_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases he : Even S.card <;> simp [he,eig,W] <;> ring
  have han:=averaged_dual hr0 hr' row (row_valid row hw) hsign.2.2 g hg hm
  unfold farClaim at hcert
  change _ ≤ 10^8*avg (fun x => Real.sqrt (1+T r g x)) at han
  dsimp only [c,d,e,o] at heq
  linarith only [han,heq,hcert,hfloor]

end YuHalfStability
end

section
open OMA.S_arxiv_2410_10147
open private T avg fhat avg_sub avg_const avg_const_mul T_sub T_const T_const_mul
  balanced_avg_indicator noise_eq_T noise_nonneg stab_dictator stab_eq_one_sub_two_avg_sqrt
  from OMAReductions.R_arxiv_2410_10147_R1

theorem OMA.solution : OMA.R_arxiv_2410_10147_R1.H1 := by
  intro n r hn hr hr' f hf k s
  cases n with
  | zero => omega
  | succ n =>
    let F : Cube (n+1) → ℝ := fun x => if f x then 1 else 0
    let g : Cube (n+1) → ℝ := fun x=>2*F x-1
    have hF (x) : F x=0 ∨ F x=1 := by dsimp [F]; split <;> simp
    have hg (x) : g x=1 ∨ g x= -1 := by dsimp [g]; rcases hF x with h|h <;> rw [h] <;> norm_num
    have hm : avg F=1/2 := balanced_avg_indicator hf
    have hgm : avg g=0 := by unfold g; rw [avg_sub,avg_const_mul,avg_const,hm]; norm_num
    have hr0 : 0<r := by linarith
    have he (x) : noise r f x=T r F x := rfl
    rw [stab_dictator,stab_eq_one_sub_two_avg_sqrt r hf]
    suffices h : Real.sqrt ((1-r)/2)+Real.sqrt ((1+r)/2) ≤ 2*avg (fun x => Real.sqrt (T r F x)) by
      simp_rw [he]; linarith
    by_cases hsmall : ∀ i : Fin (n+1), |fhat g {i}|≤14/25
    · have h:=YuHalfStability.far_cube hr.le hr' g hg hgm hsmall
      have hTF (x) : 0≤T r F x := noise_nonneg hr0.le (by linarith) f x
      have hX (x) : Real.sqrt (1+T r g x)=Real.sqrt 2*Real.sqrt (T r F x) := by
        unfold g; rw [T_sub,T_const_mul,T_const,show 1+(2*T r F x-1)=2*T r F x by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      simp_rw [hX,avg_const_mul] at h
      have hL : Real.sqrt (1-r)=Real.sqrt 2*Real.sqrt ((1-r)/2) := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]; ring_nf
      have hU : Real.sqrt (1+r)=Real.sqrt 2*Real.sqrt ((1+r)/2) := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]; ring_nf
      rw [hL,hU] at h
      exact le_of_mul_le_mul_left (a:=Real.sqrt 2) (by linarith only [h]) (by positivity)
    · push_neg at hsmall
      obtain ⟨i,hi⟩:=hsmall
      exact YuHalfStability.near_cube hr0 hr' (YuHalfStability.Scalar.loc_whole hr.le hr') F hF hm i hi.le
end
