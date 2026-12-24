import OMAReductions.R_oeis_a394258_R1_H1_R3

/-! Distinct 3-smooth numbers within four units both lie at or below 36.
After division by the gcd, either one member of the pair is one, or the
members are pure powers of two and three. Parity and the order of three
modulo eighty bound the only possible close pair. -/
namespace PrimeCompleteThirty
open OMA.S_oeis_a394258
open OMA.R_oeis_a394258_R1_H1_R3
def sixWindow (q : ℕ) : Set ℕ :=
  {m : ℕ | q < m ∧ m ≤ q+30 ∧ PrimeComplete m ∧ 6 ∣ m}

lemma three_residues (v : ℕ) :
    3^v%80=1 ∨ 3^v%80=3 ∨ 3^v%80=9 ∨ 3^v%80=27 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

lemma two_succ_not_three {t v : ℕ} (ht : 4 ≤ t) : 2^t+1 ≠ 3^v := by
  have h16 : 16 ∣ 2^t := pow_dvd_pow 2 ht
  have h5 : ¬5 ∣ 2^t := fun hd =>
    (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  have h := Nat.mod_add_div (3^v) 80
  intro he
  rcases three_residues v with hh|hh|hh|hh <;> omega

def smooth23 (s : ℕ) := ∀ p : ℕ, p.Prime → p∣s → p=2 ∨ p=3
lemma smooth_down {u v : ℕ} (h : smooth23 v) (hd : u∣v) : smooth23 u :=
  fun p hp hpu => h p hp (hpu.trans hd)

lemma near_powers {a b : ℕ} (ha : 0<a) (hb : 0<b) (hx : 2^a ≤ 3^b+4)
    (hy : 3^b ≤ 2^a+4) : 2^a≤8 ∧ 3^b≤9 := by
  have even : 2∣2^a := dvd_pow_self 2 (by omega)
  have odd : ¬2∣3^b := fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)
  have d3 : 3∣3^b := dvd_pow_self 3 (by omega)
  have n3 : ¬3∣2^a := fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  have dif : 2^a+1=3^b ∨ 3^b+1=2^a := by
    have p1 : 2^a-3^b ≤ 4 := by omega
    have p2 : 3^b-2^a ≤ 4 := by omega
    interval_cases h : 2^a-3^b <;> interval_cases k : 3^b-2^a <;> omega
  have al : a ≤ 3 := by
    by_contra! big
    rcases dif with h|h
    · exact two_succ_not_three big h
    · have div16 : 16∣2^a := pow_dvd_pow 2 big
      have e := Nat.mod_add_div (3^b) 80
      rcases three_residues b with z|z|z|z <;> omega
  have av : 2^a≤8 := Nat.pow_le_pow_right (by decide : 0<2) al
  exact ⟨av,by omega⟩

lemma two_three_near {u v : ℕ} (su : smooth23 u) (sv : smooth23 v) (hu : 1<u) (hv : 1<v)
    (co : u.Coprime v) (h2 : 2∣u) (h3 : 3∣v) (lu : u≤v+4) (lv : v≤u+4) : u≤9 ∧ v≤9 := by
  have nx : ¬3∣u := fun h => Nat.prime_three.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd h h3)
  have ny : ¬2∣v := fun h => Nat.prime_two.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd h2 h)
  have he : u=2^u.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun {p} hp hd => (su p hp hd).resolve_right (fun h => nx (h ▸ hd)))
  have hf : v=3^v.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun {p} hp hd => (sv p hp hd).resolve_left (fun h => ny (h ▸ hd)))
  have e1 : u.primeFactorsList.length ≠ 0 := by intro h; rw [h,pow_zero] at he;omega
  have e2 : v.primeFactorsList.length ≠ 0 := by intro h; rw [h,pow_zero] at hf;omega
  have H := near_powers (a:=u.primeFactorsList.length) (b:=v.primeFactorsList.length)
    (by omega) (by omega) (by omega) (by omega)
  omega

lemma coprime_close {u v : ℕ} (su : smooth23 u) (sv : smooth23 v) (hu : 0<u) (hv : 0<v)
    (co : u.Coprime v) (lu : u≤v+4) (lv : v≤u+4) : u≤9 ∧ v≤9 := by
  by_cases h1 : u=1 ∨ v=1
  · omega
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (n:=u) (by omega)
  obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd (n:=v) (by omega)
  have ne : p≠r := by
    intro eq
    exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd hpu (eq ▸ hrv))
  rcases su p hp hpu with rfl|rfl <;> rcases sv r hr hrv with rfl|rfl
  · contradiction
  · exact two_three_near su sv (by omega) (by omega) co hpu hrv lu lv
  · exact (two_three_near sv su (by omega) (by omega) co.symm hrv hpu lv lu).symm
  · contradiction

/-- Distinct 3-smooth numbers within four units both lie at or below 36. -/
theorem close_smooth {u v : ℕ} (su : smooth23 u) (sv : smooth23 v) (hu : 0<u)
    (h : u<v) (hw : v≤u+4) : v≤36 := by
  let g := u.gcd v
  let x := u/g
  let y := v/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hu
  have hd1 : g∣u := Nat.gcd_dvd_left _ _
  have hd2 : g∣v := Nat.gcd_dvd_right _ _
  have he : x*g=u := Nat.div_mul_cancel hd1
  have hf : y*g=v := Nat.div_mul_cancel hd2
  have hgl : g≤4 := by
    have := Nat.le_of_dvd (by omega : 0<v-u) (Nat.dvd_sub hd2 hd1)
    omega
  have hx : 0<x := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,Nat.zero_mul] at he
    omega
  have hy : 0<y := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,Nat.zero_mul] at hf
    omega
  have hxy : x<y := by
    by_contra! H
    have := Nat.mul_le_mul_right g H
    omega
  have hdiff : y≤x+4 := by
    by_contra! H
    have e := Nat.mul_le_mul_right g (show x+5≤y by omega)
    nlinarith
  have H := coprime_close (smooth_down su (he ▸ dvd_mul_right _ _))
    (smooth_down sv (hf ▸ dvd_mul_right _ _)) hx hy
    (Nat.coprime_div_gcd_div_gcd hg) (by omega) hdiff
  have := Nat.mul_le_mul H.2 hgl
  omega
lemma small_support {m u : ℕ} (hc : PrimeComplete m) (h5 : ¬5 ∣ m) (hd : u ∣ m) : smooth23 u := by
  intro p hp hpu
  have hpm := hpu.trans hd
  have hl := hp.two_le
  have hu : p < 5 := by
    by_contra! hh
    exact h5 (hc.2 p 5 hp (by decide) hh hpm)
  interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hp; decide)


/-- Any interval (q,q+30] above 216 contains at most two prime-complete
numbers divisible by six. One can be a multiple of thirty and one can be
supported on just two and three. -/
theorem six_in_thirty {q : ℕ} (hq : 216 ≤ q) : (sixWindow q).ncard ≤ 2 := by
  have fin : (sixWindow q).Finite := (Set.finite_Iic (q+30)).subset fun _ h => h.2.1
  have one {x y : ℕ} (hx : x ∈ sixWindow q) (hy : y ∈ sixWindow q)
      (hx5 : 5 ∣ x) (hy5 : 5 ∣ y) : x=y := by
    have hx30 : 30 ∣ x := Nat.lcm_dvd hx.2.2.2 hx5
    have hy30 : 30 ∣ y := Nat.lcm_dvd hy.2.2.2 hy5
    obtain ⟨lx,ux,_⟩ := hx
    obtain ⟨ly,uy,_⟩ := hy
    omega
  have no {x y : ℕ} (hx : x ∈ sixWindow q) (hy : y ∈ sixWindow q)
      (hxy : x < y) (hx5 : ¬5 ∣ x) (hy5 : ¬5 ∣ y) : False := by
    obtain ⟨lx,ux,hcx,u,he⟩ := hx
    obtain ⟨ly,uy,hcy,v,hf⟩ := hy
    have du : u ∣ x := ⟨6, by omega⟩
    have dv : v ∣ y := ⟨6, by omega⟩
    have := close_smooth (small_support hcx hx5 du) (small_support hcy hy5 dv)
      (by omega) (by omega) (by omega)
    omega
  have two {x y : ℕ} (hx : x ∈ sixWindow q) (hy : y ∈ sixWindow q)
      (hx5 : ¬5 ∣ x) (hy5 : ¬5 ∣ y) : x=y := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · exact no hx hy h hx5 hy5
    · exact no hy hx h hy5 hx5
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff fin).mp h
  by_cases a5 : 5 ∣ a <;> by_cases b5 : 5 ∣ b <;> by_cases c5 : 5 ∣ c <;> first
    | exact hab (one ha hb a5 b5) | exact hac (one ha hc a5 c5) | exact hbc (one hb hc b5 c5)
    | exact hab (two ha hb a5 b5) | exact hac (two ha hc a5 c5) | exact hbc (two hb hc b5 c5)


end PrimeCompleteThirty

theorem OMA.solution : OMA.R_oeis_a394258_R1_H1_R3.H1 := by
  intro q hq
  exact PrimeCompleteThirty.six_in_thirty hq
