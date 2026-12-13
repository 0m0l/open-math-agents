import OMAStatements.S_mo_165529

namespace OMA.S_mo_165529
open Finset Filter
open scoped Topology ENNReal
private def ins {n : ℕ} (p : Fin (n+1)) (σ : Perm n) : Perm (n+1) :=
  ((finSuccEquiv' 0).trans σ.optionCongr).trans (finSuccEquiv' p).symm

private lemma ins_zero {n : ℕ} (p : Fin (n+1)) (σ : Perm n) : ins p σ 0 = p := by simp [ins]
private lemma ins_succ {n : ℕ} (p : Fin (n+1)) (σ : Perm n) (i : Fin n) :
    ins p σ i.succ = p.succAbove (σ i) := by
  change ((finSuccEquiv' p).symm (σ.optionCongr (finSuccEquiv' 0 i.succ))) = _
  rw [← Fin.succAbove_zero,finSuccEquiv'_succAbove]
  simp

private noncomputable def insertEquiv (n : ℕ) : (Fin (n+1) × Perm n) ≃ Perm (n+1) := by
  apply Equiv.ofBijective (fun ps => ins ps.1 ps.2)
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,by simp [Perm,Fintype.card_perm,Nat.factorial_succ]⟩
  rintro ⟨i,σ⟩ ⟨j,τ⟩ h
  have hp := congrArg (fun f : Perm (n+1) => f 0) h
  simp only [ins_zero] at hp
  subst j
  congr 1
  apply Equiv.ext
  intro k
  have hσ := congrArg (fun f : Perm (n+1) => f k.succ) h
  exact i.succAbove_right_injective (by simpa only [ins_succ] using hσ)

private lemma ins_count {n : ℕ} (p : Fin (n+1)) (σ : Perm n) :
    inversions (ins p σ) = p.val + inversions σ := by
  let τ := ins p σ
  have hrow : (∑ j, if 0<j ∧ τ j<τ 0 then 1 else 0) = p.val := by
    have hh (j : Fin (n+1)) : (0<j ∧ τ j<τ 0) ↔ τ j<p := by
      rw [show τ 0=p from ins_zero p σ]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      exact Fin.pos_iff_ne_zero.mpr (fun hj => by simp [hj,τ,ins_zero] at h)
    simp only [hh]
    rw [Equiv.sum_comp τ (fun x => if x<p then 1 else 0),← Finset.sum_filter]
    have he : univ.filter (fun x => x<p)=Finset.Iio p := by ext; simp
    simp [he,Fin.card_Iio]
  unfold inversions
  rw [Fin.sum_univ_succ]
  rw [show (∑ j, if 0<j ∧ ins p σ j < ins p σ 0 then 1 else 0) = p.val from hrow]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [Fin.not_lt_zero,false_and,if_false,zero_add,Fin.succ_lt_succ_iff,ins_succ]
  apply sum_congr rfl
  intro j _
  change (if i<j ∧ p.succAboveOrderEmb (σ j)<p.succAboveOrderEmb (σ i) then 1 else 0) = _
  simp only [OrderEmbedding.lt_iff_lt]

private lemma sum_insert (n : ℕ) (f : ℕ → ℝ) :
    (∑ σ : Perm (n+1), f (inversions σ)) = ∑ i : Fin (n+1), ∑ σ : Perm n, f (i.val+inversions σ) := by
  rw [← (insertEquiv n).sum_comp (fun σ => f (inversions σ)),Fintype.sum_prod_type]
  simp only [show ∀ ps, insertEquiv n ps = ins ps.1 ps.2 from fun _ => rfl, ins_count]

private noncomputable def center (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/4
private noncomputable def mom (n r : ℕ) : ℝ := average n (fun σ => ((inversions σ:ℝ)-center n)^r)
private noncomputable def digits (n r : ℕ) : ℝ := (∑ i : Fin (n+1), ((i.val:ℝ)-(n:ℝ)/2)^r)/((n:ℝ)+1)

private lemma mom_step (n r : ℕ) :
    mom (n+1) r = ∑ k ∈ range (r+1), r.choose k * mom n k * digits n (r-k) := by
  have hfac : (n.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi (i : Fin (n+1)) (k : ℕ) :
      ((i.val+k:ℕ):ℝ)-center (n+1) = ((k:ℝ)-center n)+((i.val:ℝ)-(n:ℝ)/2) := by
    simp only [center,Nat.cast_add,Nat.cast_one]; ring
  unfold mom average digits
  rw [sum_insert n (fun k => ((k:ℝ)-center (n+1))^r)]
  simp only [hi,add_pow]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hN : (n:ℝ)+1≠0 := by positivity
  apply (div_eq_iff (mul_ne_zero hN hfac)).mpr
  rw [sum_mul]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Perm n))) (t := range (r+1))]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  let a (σ : Perm n) := ((inversions σ:ℝ)-center n)^k
  let b (i : Fin (n+1)) := ((i.val:ℝ)-(n:ℝ)/2)^(r-k)
  let c : ℝ := r.choose k
  calc
    _ = (∑ i, (∑ σ, a σ)*b i)*c := by simp only [a,b,c,sum_mul]
    _ = _ := by
      change (∑ i, (∑ σ, a σ)*b i)*c = c*((∑ σ, a σ)/(n.factorial:ℝ))*((∑ i,b i)/((n:ℝ)+1))*(((n:ℝ)+1)*(n.factorial:ℝ))
      rw [← mul_sum]
      field_simp

private noncomputable def rawSum (n r : ℕ) : ℝ := ∑ i ∈ range (n+1), (i:ℝ)^r

private def rawP0 (x : ℝ) : ℝ := (x+1)
private noncomputable def rawP1 (x : ℝ) : ℝ := (x^2+x)/2
private noncomputable def rawP2 (x : ℝ) : ℝ := (2*x^3+3*x^2+x)/6
private noncomputable def rawP3 (x : ℝ) : ℝ := (x^4+2*x^3+x^2)/4
private noncomputable def rawP4 (x : ℝ) : ℝ := (6*x^5+15*x^4+10*x^3-x)/30
private noncomputable def rawP5 (x : ℝ) : ℝ := (2*x^6+6*x^5+5*x^4-x^2)/12
private noncomputable def rawP6 (x : ℝ) : ℝ := (6*x^7+21*x^6+21*x^5-7*x^3+x)/42
private noncomputable def rawP7 (x : ℝ) : ℝ := (3*x^8+12*x^7+14*x^6-7*x^4+2*x^2)/24
private noncomputable def rawP8 (x : ℝ) : ℝ := (10*x^9+45*x^8+60*x^7-42*x^5+20*x^3-3*x)/90
private def digitP0 (_x : ℝ) : ℝ := 1
private def digitP1 (_x : ℝ) : ℝ := 0
private noncomputable def digitP2 (x : ℝ) : ℝ := (x^2+2*x)/12
private def digitP3 (_x : ℝ) : ℝ := 0
private noncomputable def digitP4 (x : ℝ) : ℝ := (3*x^4+12*x^3+8*x^2-8*x)/240
private def digitP5 (_x : ℝ) : ℝ := 0
private noncomputable def digitP6 (x : ℝ) : ℝ := (3*x^6+18*x^5+24*x^4-24*x^3-32*x^2+32*x)/1344
private def digitP7 (_x : ℝ) : ℝ := 0
private noncomputable def digitP8 (x : ℝ) : ℝ := (5*x^8+40*x^7+80*x^6-80*x^5-256*x^4+256*x^3+384*x^2-384*x)/11520
private def momentP0 (_x : ℝ) : ℝ := 1
private def momentP1 (_x : ℝ) : ℝ := 0
private noncomputable def momentP2 (x : ℝ) : ℝ := (2*x^3+3*x^2-5*x)/72
private def momentP3 (_x : ℝ) : ℝ := 0
private noncomputable def momentP4 (x : ℝ) : ℝ := (100*x^6+228*x^5-455*x^4-870*x^3+625*x^2+372*x)/43200
private def momentP5 (_x : ℝ) : ℝ := 0
private noncomputable def momentP6 (x : ℝ) : ℝ := (9800*x^9+22932*x^8-74742*x^7-188685*x^6+158235*x^5+473193*x^4-9233*x^3-273420*x^2-118080*x)/30481920
private def momentP7 (_x : ℝ) : ℝ := 0
private noncomputable def momentP8 (x : ℝ) : ℝ := (490000*x^12+823200*x^11-5709352*x^10-11556360*x^9+20198985*x^8+58167900*x^7-3115546*x^6-108556980*x^5-89545535*x^4+25673400*x^3+79382448*x^2+33747840*x)/7838208000

private lemma rawSum_succ (n k : ℕ) : rawSum (n+1) k = rawSum n k + ((n:ℝ)+1)^k := by
  simp only [rawSum,sum_range_succ,Nat.cast_add,Nat.cast_one]

set_option maxHeartbeats 800000 in
private lemma raw_moments (n : ℕ) :
    rawSum n 0 = rawP0 n ∧
    rawSum n 1 = rawP1 n ∧
    rawSum n 2 = rawP2 n ∧
    rawSum n 3 = rawP3 n ∧
    rawSum n 4 = rawP4 n ∧
    rawSum n 5 = rawP5 n ∧
    rawSum n 6 = rawP6 n ∧
    rawSum n 7 = rawP7 n ∧
    rawSum n 8 = rawP8 n := by
  induction n with
  | zero => norm_num [rawSum, rawP0, rawP1, rawP2, rawP3, rawP4, rawP5, rawP6, rawP7, rawP8]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [rawSum_succ] <;>
      simp only [Nat.cast_add, Nat.cast_one, h0, h1, h2, h3, h4, h5, h6, h7, h8,
        rawP0, rawP1, rawP2, rawP3, rawP4, rawP5, rawP6, rawP7, rawP8] <;> ring

private lemma digits_expand (n r : ℕ) : digits n r =
    (∑ k ∈ range (r+1), rawSum n k * (-(n:ℝ)/2)^(r-k) * r.choose k)/((n:ℝ)+1) := by
  unfold digits
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i:ℝ)-(n:ℝ)/2)^r) (n+1)]
  simp_rw [sub_eq_add_neg,add_pow]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [rawSum,sum_mul,neg_div]

set_option maxHeartbeats 800000 in
private lemma digit_moments (n : ℕ) :
    digits n 0 = digitP0 n ∧
    digits n 1 = digitP1 n ∧
    digits n 2 = digitP2 n ∧
    digits n 3 = digitP3 n ∧
    digits n 4 = digitP4 n ∧
    digits n 5 = digitP5 n ∧
    digits n 6 = digitP6 n ∧
    digits n 7 = digitP7 n ∧
    digits n 8 = digitP8 n := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := raw_moments n
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [digits_expand] <;>
    norm_num [sum_range_succ, Nat.choose, r0, r1, r2, r3, r4, r5, r6, r7, r8] <;>
    simp only [rawP0, rawP1, rawP2, rawP3, rawP4, rawP5, rawP6, rawP7, rawP8,
      digitP0, digitP1, digitP2, digitP3, digitP4, digitP5, digitP6, digitP7, digitP8] <;>
    field_simp <;> ring

private lemma mom_zero (k : ℕ) : mom 0 k = (0:ℝ)^k := by
  simp [mom,average,inversions,center,Perm]

set_option maxHeartbeats 800000 in
private lemma moments (n : ℕ) :
    mom n 0 = momentP0 n ∧ mom n 1 = momentP1 n ∧ mom n 2 = momentP2 n ∧
    mom n 3 = momentP3 n ∧ mom n 4 = momentP4 n ∧ mom n 5 = momentP5 n ∧
    mom n 6 = momentP6 n ∧ mom n 7 = momentP7 n ∧ mom n 8 = momentP8 n := by
  induction n with
  | zero => norm_num [mom_zero,momentP0,momentP1,momentP2,momentP3,momentP4,momentP5,momentP6,momentP7,momentP8]
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := ih
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := digit_moments n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [mom_step] <;>
      norm_num [sum_range_succ, Nat.choose, d0, d1, d2, d3, d4, d5, d6, d7, d8,
        h0, h1, h2, h3, h4, h5, h6, h7, h8] <;>
      simp only [digitP0, digitP1, digitP2, digitP3, digitP4, digitP5, digitP6, digitP7, digitP8,
        momentP0, momentP1, momentP2, momentP3, momentP4, momentP5, momentP6, momentP7, momentP8] <;> ring

private noncomputable def denom (n : ℕ) : ℝ := 1+center n
private noncomputable def trunc (m y : ℝ) := ∑ k ∈ range 8, ((-1:ℝ)^k/m^(k+1))*y^k

private lemma trunc_eq (m y : ℝ) (hm : 0 < m) (hy : 1 ≤ m+y) :
    (m+y)⁻¹ = trunc m y + y^8/(m^8*(m+y)) := by
  have h : m+y ≠ 0 := by linarith
  norm_num [trunc,sum_range_succ]
  field_simp
  ring

private lemma average_mono (n : ℕ) {f g : Perm n → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    average n f ≤ average n g := div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)

private lemma avg_add (n : ℕ) (f g : Perm n → ℝ) :
    average n (fun σ => f σ + g σ) = average n f + average n g := by
  simp only [average,sum_add_distrib,add_div]

private lemma avg_mul (n : ℕ) (c : ℝ) (f : Perm n → ℝ) :
    average n (fun σ => c*f σ) = c*average n f := by
  simp only [average,← mul_sum,mul_div_assoc]

private lemma avg_trunc (n : ℕ) :
    average n (fun σ => trunc (denom n) ((inversions σ:ℝ)-center n)) =
      (denom n)⁻¹ + momentP2 n/(denom n)^3 + momentP4 n/(denom n)^5 + momentP6 n/(denom n)^7 := by
  calc
    _ = ∑ k ∈ range 8, ((-1:ℝ)^k/(denom n)^(k+1))*mom n k := by
      unfold average trunc mom
      rw [sum_comm,Finset.sum_div]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum,mul_div_assoc]
      rfl
    _ = _ := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩ := moments n
      norm_num [sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7,momentP0,momentP1,momentP3,momentP5,momentP7]
      ring

private lemma inv_bounds (n : ℕ) (hn : 2≤n) :
    let m := denom n
    let a := m⁻¹ + momentP2 n/m^3 + momentP4 n/m^5 + momentP6 n/m^7
    a ≤ reciprocal n ∧ reciprocal n ≤ a + momentP8 n/m^8 := by
  have hp : 0<denom n := by
    have h : (2:ℝ)≤n := by exact_mod_cast hn
    have h' : 0≤(n:ℝ)-1 := by linarith
    dsimp [denom,center]; positivity
  let Y (σ : Perm n) := (inversions σ:ℝ)-center n
  have hy (σ : Perm n) : denom n+Y σ=(inversions σ:ℝ)+1 := by dsimp [denom,Y]; ring
  have h1 (σ : Perm n) : 1≤denom n+Y σ := by rw [hy]; linarith [Nat.cast_nonneg (α:=ℝ) (inversions σ)]
  have hge (σ : Perm n) := trunc_eq (denom n) (Y σ) hp (h1 σ)
  dsimp only
  rw [← avg_trunc]
  constructor
  · apply average_mono
    intro σ
    rw [← hy, hge]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (mul_nonneg (by positivity) ((by linarith [h1 σ]) : 0≤ denom n + Y σ)))
  · obtain ⟨_,_,_,_,_,_,_,_,hm8⟩ := moments n
    rw [← hm8,div_eq_mul_inv,mul_comm (mom n 8)]
    change reciprocal n ≤ average n (fun σ => trunc (denom n) (Y σ)) + ((denom n)^8)⁻¹ * average n (fun σ => (Y σ)^8)
    rw [← avg_mul,← avg_add]
    apply average_mono
    intro σ
    rw [← hy,hge]
    apply add_le_add_right
    calc
      (Y σ)^8 / ((denom n)^8*(denom n+Y σ)) = (Y σ)^8/(denom n)^8/(denom n+Y σ) := (div_div _ _ _).symm
      _ ≤ (Y σ)^8/(denom n)^8 := div_le_self (by positivity) (h1 σ)
      _ = _ := by simp [Y,div_eq_mul_inv,mul_comm]

private lemma clear_lower (x m b d e : ℝ) (hx : x≠0) (hm : m≠0) :
    (m⁻¹+b/m^3+d/m^5+e/m^7 - (4/x^2+52/(9*x^3)-100/x^4))*(x^4*m^8) =
    (m^7+b*m^5+d*m^3+e*m)*x^4 - (4*x^2+52/9*x-100)*m^8 := by
  field_simp

private lemma clear_upper (x m b d e f : ℝ) (hx : x≠0) (hm : m≠0) :
    (4/x^2+52/(9*x^3)+100/x^4-(m⁻¹+b/m^3+d/m^5+e/m^7+f/m^8))*(x^4*m^8) =
    (4*x^2+52/9*x+100)*m^8 - (m^7+b*m^5+d*m^3+e*m+f)*x^4 := by
  field_simp

private lemma envelopes (x : ℝ) (hx : 2≤x) :
    let m := 1+x*(x-1)/4
    let a := m⁻¹ + momentP2 x/m^3 + momentP4 x/m^5 + momentP6 x/m^7
    4/x^2+(52:ℝ)/(9*x^3)-100/x^4 ≤ a ∧
    a+momentP8 x/m^8 ≤ 4/x^2+(52:ℝ)/(9*x^3)+100/x^4 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  dsimp only
  have hx : 0 < 2+y := by linarith
  have hm : 0 < 1+(2+y)*(2+y-1)/4 := by nlinarith [sq_nonneg y]
  constructor
  · apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right (show 0 < (2+y)^4*(1+(2+y)*(2+y-1)/4)^8 by positivity)).mp
    rw [clear_lower _ _ _ _ _ hx.ne' hm.ne']
    unfold momentP2 momentP4 momentP6
    ring_nf
    positivity
  · apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right (show 0 < (2+y)^4*(1+(2+y)*(2+y-1)/4)^8 by positivity)).mp
    rw [clear_upper _ _ _ _ _ _ hx.ne' hm.ne']
    unfold momentP2 momentP4 momentP6 momentP8
    ring_nf
    positivity

private lemma estimate (n : ℕ) (hn : 2≤n) :
    |reciprocal n - (4/(n:ℝ)^2+52/(9*(n:ℝ)^3))| ≤ 100/(n:ℝ)^4 := by
  obtain ⟨hl,hh⟩ := inv_bounds n hn
  obtain ⟨ha,hb⟩ := envelopes (n:ℝ) (by exact_mod_cast hn)
  dsimp only [denom,center] at hl hh
  exact abs_le.mpr ⟨by linarith [ha.trans hl],by linarith [hh.trans hb]⟩

private lemma second_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^3*(reciprocal n-4/(n:ℝ)^2)) atTop (𝓝 (52/9:ℝ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hup : ∀ᶠ n : ℕ in atTop,
      ‖(n:ℝ)^3*(reciprocal n-4/(n:ℝ)^2)-52/9‖ ≤ 100/(n:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have hid : (n:ℝ)^3*(reciprocal n-4/(n:ℝ)^2)-52/9 =
        (n:ℝ)^3*(reciprocal n-(4/(n:ℝ)^2+52/(9*(n:ℝ)^3))) := by field_simp; ring
    rw [hid,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)^3)]
    calc
      _ ≤ (n:ℝ)^3*(100/(n:ℝ)^4) := mul_le_mul_of_nonneg_left (estimate n hn) (by positivity)
      _ = _ := by field_simp
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hup
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma raw_infinite (n : ℕ) : unshifted n = ⊤ := by
  have h : inversions (1:Perm n)=0 := by
    have hh (i j : Fin n) : ¬(i < j ∧ j < i) := fun h => (lt_asymm h.1 h.2)
    simp [inversions,hh]
  have hs : (∑ σ : Perm n, ((inversions σ:ℝ≥0∞))⁻¹) = ⊤ :=
    ENNReal.sum_eq_top.mpr ⟨1,mem_univ _,by simp [h]⟩
  rw [unshifted,hs,ENNReal.top_div_of_ne_top (by simp)]

end OMA.S_mo_165529
open OMA.S_mo_165529 in
theorem OMA.solution : type_of% @OMA.S_mo_165529.main := by
  exact ⟨raw_infinite,estimate,second_limit⟩
