import OMAReductions.R_OeisA160324_conjecture4_R1_H1_R1

-- Reduction OeisA160324.conjecture4.R1.H1.R1.H3.R1 of step OeisA160324.conjecture4.R1.H1.R1.H3
-- Credit: @qadmium

namespace OMA.R_OeisA160324_conjecture4_R1_H1_R1_H3_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4ba5ff8d55d6ff16a37a31196bba7e71c10989a/proofs/mo-98278.lean#L1093-L1130 (via LTS Wiki)
private theorem thue_pigeonhole {p : ℕ} (hp_pos : 0 < p) (u : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| ≤ (Nat.sqrt (2*p) : ℤ) ∧ |y| ≤ (Nat.sqrt (p/2) : ℤ) ∧
      (p : ℤ) ∣ (x - u * y) := by
  set a := Nat.sqrt (2*p)
  set b := Nat.sqrt (p/2)
  have ha : 2*p < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have hb : p/2 < (b+1)*(b+1) := Nat.lt_succ_sqrt _
  have hp : p < 2*((b+1)*(b+1)) := by omega
  have hlt : p < (a+1)*(b+1) := by
    have hmul := Nat.mul_lt_mul_of_lt_of_lt ha hp
    by_contra! hh
    have hc := Nat.mul_le_mul hh hh
    nlinarith only [hmul, hc]
  let I := Finset.range (a+1)
  let J := Finset.range (b+1)
  have hcard : p < (I ×ˢ J).card := by
    simpa only [I, J, card_product, card_range] using hlt
  let f : ℕ × ℕ → Fin p := fun q =>
    ⟨(((q.1 : ℤ) - u * (q.2 : ℤ)).emod (p : ℤ)).toNat, by
      have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hnn := Int.emod_nonneg ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz.ne'
      have hlt := Int.emod_lt_of_pos ((q.1 : ℤ) - u * (q.2 : ℤ)) hpz
      exact (Int.toNat_lt hnn).mpr hlt⟩
  have hcard' : (Finset.univ : Finset (Fin p)).card < (I ×ˢ J).card := by simpa using hcard
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' (f := f) fun _ _ => mem_univ _
  simp only [I, J, mem_product, mem_range] at hq₁ hq₂
  refine ⟨(q₁.1 : ℤ) - (q₂.1 : ℤ), (q₁.2 : ℤ) - (q₂.2 : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra h
    apply hne
    ext <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    have hval : (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ)).toNat =
        (((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ)).toNat := by
      exact congrArg Fin.val hfeq
    have hn1 := Int.emod_nonneg ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) hpz.ne'
    have hn2 := Int.emod_nonneg ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) hpz.ne'
    have hmod : ((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) % (p : ℤ) =
        ((q₂.1 : ℤ) - u * (q₂.2 : ℤ)) % (p : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hval
      rwa [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at this
    have hdvd : (p : ℤ) ∣ (((q₁.1 : ℤ) - u * (q₁.2 : ℤ)) - ((q₂.1 : ℤ) - u * (q₂.2 : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    convert hdvd using 1; ring

private lemma sq_three (a : ℤ) : a^2%3 = if a%3=0 then 0 else 1 := by
  have e : a^2%3=(a%3)^2%3 := by simpa only [pow_two] using Int.mul_emod a a 3
  rw [e]
  have lo : 0 ≤ a%3 := by omega
  have hi : a%3 < 3 := by omega
  interval_cases a%3 <;> decide

lemma split_three (p : ℕ) (hp6 : p%6=1) (u : ℤ) (hu : (p:ℤ) ∣ u^2+3) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (p:ℤ) = a^2+3*b^2 := by
  obtain ⟨x,y,ne,hx,hy,he⟩ := thue_pigeonhole (p:=p) (by omega) u
  have hd : (p:ℤ) ∣ x^2+3*y^2 := by
    rw [show x^2+3*y^2=(x-u*y)*(x+u*y)+(u^2+3)*y^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hu _)
  obtain ⟨k,hk⟩ := hd
  have bound (z : ℤ) (m : ℕ) (hz : |z| ≤ (m.sqrt:ℤ)) : z^2 ≤ (m:ℤ) := by
    have he : (m.sqrt:ℤ)^2 ≤ (m:ℤ) := by exact_mod_cast Nat.sqrt_le' m
    rw [← sq_abs]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg z) hz _) he
  have hh := bound x (2*p) hx
  have hl := bound y (p/2) hy
  push_cast at hh
  have hp : (0:ℤ)<p := by omega
  have hl' : 2*y^2 ≤ (p:ℤ) := by omega
  have hk0 : 0 < k := by
    by_contra! hn
    have bad := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    rcases ne with e|e
    · linarith [sq_pos_of_ne_zero e,sq_nonneg y]
    · linarith [sq_pos_of_ne_zero e,sq_nonneg x]
  have hk1 : k ≤ 3 := by
    by_contra! hn
    have ht := mul_le_mul_of_nonneg_left (show (4:ℤ) ≤ k by omega) hp.le
    linarith
  have sx := sq_three x
  interval_cases k
  · exact ⟨|x|,|y|,abs_nonneg _,abs_nonneg _,by rw [sq_abs,sq_abs]; linarith⟩
  · split_ifs at sx <;> omega
  · have ex : x = 3*(x/3) := by split_ifs at sx <;> omega
    rw [ex] at hk
    exact ⟨|y|,|x/3|,abs_nonneg _,abs_nonneg _,by rw [sq_abs,sq_abs]; linarith⟩

lemma squareEight (x : ℤ) :
    x^2%8 = if x%2=1 then 1 else if x%4=2 then 4 else 0 := by
  have e : x^2%8=(x%8)^2%8 := by simpa only [pow_two] using Int.mul_emod x x 8
  rw [e,show x%2=x%8%2 by omega,show x%4=x%8%4 by omega]
  have lo : 0 ≤ x%8 := by omega
  have hi : x%8 < 8 := by omega
  interval_cases x%8 <;> decide

set_option maxHeartbeats 3600000 in
lemma six_sectors (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (a^2+3*b^2)%6=1) :
    ∃ u v : ℤ, -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧ u^2+3*v^2 = 4*3367*(a^2+3*b^2) := by
  have ha3 : a%3≠0 := by
    have h1 := sq_three a
    split_ifs at h1 <;> omega
  have hp : (a+b)%2=1 := by
    have h1 := squareEight a
    have h2 := squareEight b
    split_ifs at h1 h2 <;> omega
  clear h
  by_cases r : a%3 = 1
  · by_cases d : (a-b)%4 = 1
    · by_cases side : 129*b ≤ 89*a
      · exact ⟨89*a-129*b,43*a+89*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨201*b-a,67*a+b,by omega,by omega,by omega,by omega,by ring⟩
    by_cases s : (a+b)%4 = 3
    · by_cases side : 99*b ≤ 101*a
      · exact ⟨101*a-99*b,33*a+101*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨171*b-61*a,57*a+61*b,by omega,by omega,by omega,by omega,by ring⟩
    · by_cases side : 89*b ≤ 43*a
      · exact ⟨89*a+129*b,43*a-89*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨177*b-55*a,59*a+55*b,by omega,by omega,by omega,by omega,by ring⟩
  · by_cases d : (a-b)%4 = 1
    · by_cases side : 69*b ≤ 109*a
      · exact ⟨109*a-69*b,23*a+109*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨61*a+171*b,61*b-57*a,by omega,by omega,by omega,by omega,by ring⟩
    by_cases s : (a+b)%4 = 3
    · by_cases side : 27*b ≤ 115*a
      · exact ⟨115*a-27*b,9*a+115*b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨55*a+177*b,55*b-59*a,by omega,by omega,by omega,by omega,by ring⟩
    · by_cases side : b ≤ 67*a
      · exact ⟨a+201*b,67*a-b,by omega,by omega,by omega,by omega,by ring⟩
      · exact ⟨55*a+177*b,55*b-59*a,by omega,by omega,by omega,by omega,by ring⟩

lemma multiplier (n x m : ℕ) (h : 6*n+1=6*x^2+3367*m)
    (hr : ∃ r : ℤ, (m:ℤ) ∣ r^2+3) :
    ∃ u v : ℤ, -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧
      24*(n:ℤ)+4 = 24*(x:ℤ)^2+u^2+3*v^2 := by
  obtain ⟨r,hr⟩ := hr
  have hm : m%6=1 := by omega
  obtain ⟨a,b,ha,hb,he⟩ := split_three m hm r hr
  obtain ⟨u,v,hu,hu6,hv,hv4,heq⟩ := six_sectors a b ha hb (by rw [← he]; omega)
  refine ⟨u,v,hu,hu6,hv,hv4,?_⟩
  zify at h
  linarith

private lemma one_shift {α : Type} (s : List α) (f : α → ℕ) (r : α → ℕ) (n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r i <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ (m : ℕ) (i : α), i ∈ s ∧ (r i).testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r i <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ (m : ℕ) (i : α), i ∈ s ∧ (r i).testBit m = true ∧ n = m + f i by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| (r i <<< f i))).testBit n = true from h) with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨n-f i, i, by simp, hr, by omega⟩
    · obtain ⟨m,j,hj,hb,he⟩ := h'
      exact .inr ⟨m, j, List.mem_cons_of_mem i hj, hb, he⟩

private def block {α : Type} (xs : α → List ℕ) (f : α → ℕ → ℕ)
    (r a b : ℕ) (j : α) : ℕ :=
  ((xs j).filter fun i ↦ (a + f j i) % 8 == r).foldl
    (fun v i ↦ v ||| (b <<< ((a + f j i) / 8))) 0

private def layer {α : Type} (prev : List (ℕ × ℕ)) (js : List α)
    (xs : α → List ℕ) (f : α → ℕ → ℕ) (r : ℕ) : ℕ :=
  ((prev.product js).filter fun p ↦ (p.1.1 + f p.2 0) % 8 == r).foldl
    (fun w p ↦ w ||| block xs f r p.1.1 p.1.2 p.2) 0

private lemma layer_bit {α : Type} (prev : List (ℕ × ℕ)) (js : List α)
    (xs : α → List ℕ) (f : α → ℕ → ℕ) (r n : ℕ)
    (h : (layer prev js xs f r).testBit n = true) :
    ∃ (a b m : ℕ) (j : α) (i : ℕ), (a,b) ∈ prev ∧ j ∈ js ∧ b.testBit m = true ∧
      8*n+r = 8*m+a+f j i := by
  obtain ⟨k,⟨⟨a,b⟩,j⟩,hp,hk,ek⟩ := one_shift
    ((prev.product js).filter fun p ↦ (p.1.1 + f p.2 0) % 8 == r)
    (fun _ ↦ 0) (fun p ↦ block xs f r p.1.1 p.1.2 p.2) n (by
      simpa only [layer, Nat.shiftLeft_zero] using h)
  obtain ⟨ha,hj⟩ := List.mem_product.mp (List.mem_filter.mp hp).1
  obtain ⟨m,i,hi,hb,he⟩ := one_shift
    ((xs j).filter fun i ↦ (a + f j i) % 8 == r)
    (fun i ↦ (a + f j i) / 8) (fun _ ↦ b) k hk
  have hr : (a + f j i) % 8 = r := eq_of_beq (List.mem_filter.mp hi).2
  exact ⟨a,b,m,j,i,ha,hj,hb,by omega⟩

private def hexag (j i : ℕ) : ℕ :=
  let z := 8*i+j
  z*(2*z-1)

private def pentag (j i : ℕ) : ℕ :=
  let y := 16*i+j
  y*(3*y-1)/2

private def hexes : List (ℕ × ℕ) :=
  (List.range 8).map fun r ↦
    (r, layer [(0,1)] (List.range 8) (fun _ ↦ List.range 64) hexag r)

private def pairs : List (ℕ × ℕ) :=
  (List.range 8).map fun r ↦
    (r, layer hexes (List.range 16) (fun _ ↦ List.range 34) pentag r)

private def bases : List ℕ :=
  (List.range 46).flatMap fun q ↦ (List.range 4).map fun j ↦ 128*q+j

private def part (b j : ℕ) : ℕ :=
  (List.range 32).foldl (fun v i ↦ v ||| (b <<< (i*(2*i+j)))) 0

private def full (r : ℕ) : ℕ :=
  ((pairs.product bases).filter fun p ↦ (p.1.1 + p.2^2) % 8 == r).foldl
    (fun v p ↦ v ||| (part p.1.2 p.2 <<< ((p.1.1 + p.2^2) / 8))) 0

private def covered (r : ℕ) : Prop :=
  full r % 2^4194304 = 2^4194304 - 1

set_option maxHeartbeats 1300000 in
private lemma certify_lane (n : ℕ) (hn : n < 33554432) (h : covered (n%8)) :
    ∃ (x : ℕ) (u v : ℤ), -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧
      24*(n:ℤ)+4 = 24*(x:ℤ)^2+u^2+3*v^2 := by
  unfold covered at h
  have hn' : n/8 < 4194304 := by omega
  have e := congrArg (fun w : ℕ ↦ w.testBit (n/8)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hn',
    decide_true, Bool.true_and] at e
  obtain ⟨m,⟨⟨a,b⟩,j⟩,hp,hb,em⟩ := one_shift
    ((pairs.product bases).filter fun p ↦ (p.1.1 + p.2^2) % 8 == n%8)
    (fun p ↦ (p.1.1 + p.2^2) / 8) (fun p ↦ part p.1.2 p.2) (n/8) e
  obtain ⟨hp,hr⟩ := List.mem_filter.mp hp
  have hr' : (a+j^2)%8 = n%8 := eq_of_beq hr
  change n/8 = m + (a+j^2)/8 at em
  obtain ⟨l,i,_,hl,ei⟩ := one_shift (List.range 32) (fun i ↦ i*(2*i+j)) (fun _ ↦ b) m hb
  let x := 4*i+j
  have hx : x^2 = 8*(i*(2*i+j))+j^2 := by unfold x; ring
  obtain ⟨r,_,er⟩ := List.mem_map.mp (List.mem_product.mp hp).1
  cases er
  obtain ⟨d,g,k,u,v,hd,_,hg,ey⟩ :=
    layer_bit hexes (List.range 16) (fun _ ↦ List.range 34) pentag a l hl
  obtain ⟨s,_,es⟩ := List.mem_map.mp hd
  cases es
  obtain ⟨t,b',k',w,p,ht,_,hk,ez⟩ :=
    layer_bit [(0,1)] (List.range 8) (fun _ ↦ List.range 64) hexag d k hg
  have htb := List.mem_singleton.mp ht
  cases htb
  change (2^0 : ℕ).testBit k' = true at hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  let y := 16*v+u
  let z := 8*p+w
  change 8*l+a = 8*k+d+y*(3*y-1)/2 at ey
  change 8*k+d = 8*k'+0+z*(2*z-1) at ez
  have py : y*(3*y-1)/2*2 + y = 3*y^2 := by
    have mul : y*(3*y-1)+y=3*y^2 := by
      by_cases z0 : y=0
      · simp [z0]
      have eq : 3*y = 3*y-1+1 := by omega
      nlinarith
    have even : y*(3*y-1)%2=0 := by
      rw [Nat.mul_mod]
      have : y%2=0 ∨ (3*y-1)%2=0 := by omega
      rcases this with a|a <;> simp [a]
    omega
  have pz : z*(2*z-1)+z = 2*z^2 := by
    by_cases z0 : z=0
    · simp [z0]
    have eq : 2*z = 2*z-1+1 := by omega
    nlinarith
  have eq : 2*n+y+2*z=2*x^2+3*y^2+4*z^2 := by omega
  refine ⟨x,6*(y:ℤ)-1,4*(z:ℤ)-1,by omega,by omega,by omega,by omega,?_⟩
  zify at eq
  linarith

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
lemma finite_quadrant (n : ℕ) (hn : n < 33554432) :
    ∃ (x : ℕ) (u v : ℤ), -1 ≤ u ∧ u%6=5 ∧ -1 ≤ v ∧ v%4=3 ∧
      24*(n:ℤ)+4 = 24*(x:ℤ)^2+u^2+3*v^2 := by
  apply certify_lane n hn
  have hi : n%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases n%8 <;> unfold covered <;> decide +kernel

lemma moment_sign (u v : ℝ) (h : u ≤ 0 ∨ v ≤ 0) :
    let R := Real.sqrt (u^2+v^2)
    5*(u*v)*(u^2+v^2) + 5*(u*v)*R*(u+v) + 4*(u*v)^2 ≤ 0 := by
  intro R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have h3 : 0 ≤ 3*R+2*(u+v) := by
    by_contra! hh
    have hlt : (3*R)^2 < (-(2*(u+v)))^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    nlinarith [sq_nonneg (u-v)]
  have h1 : u*v*(R+(u+v)) ≤ 0 := by
    by_cases e : u*v ≤ 0
    · apply mul_nonpos_of_nonpos_of_nonneg e
      by_contra! he
      have hlt : R^2 < (-(u+v))^2 :=
        pow_lt_pow_left₀ (by linarith) hR (by decide)
      nlinarith
    have hneg : u < 0 ∧ v < 0 := by
      rcases mul_pos_iff.mp (not_le.mp e) with a|a
      · rcases h with h|h <;> linarith
      · exact a
    apply mul_nonpos_of_nonneg_of_nonpos (not_le.mp e).le
    by_contra! he
    have hlt : (-(u+v))^2 < R^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    nlinarith
  have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h3
  linear_combination h2 - 3 * u*v * hR2

def H1 : Prop :=
  ∀ n : ℕ, n%49≠8 → 33554432 ≤ n →
    (¬ ∃ x m : ℕ, 6*n+1=6*x^2+3367*m ∧ ∃ r : ℤ, (m:ℤ) ∣ r^2+3) →
    let L := 24*(n:ℤ)+4
    let S := (range (n+1) ×ˢ Icc (-L) L ×ˢ Icc (-L) L).filter fun p =>
      p.2.1%6=5 ∧ p.2.2%4=3 ∧ L = 24*(p.1:ℤ)^2 + p.2.1^2 + 3*p.2.2^2
    let u := fun p : ℕ × ℤ × ℤ => (p.2.1 : ℝ)
    let v := fun p : ℕ × ℤ × ℤ => Real.sqrt 3 * (p.2.2 : ℝ)
    0 ≤ ∑ p ∈ S, (5*(u p*v p)*((u p)^2+(v p)^2) + 2*(u p*v p)^2)

def H2 : Prop :=
  ∀ n : ℕ, n%49≠8 → 33554432 ≤ n →
    (¬ ∃ x m : ℕ, 6*n+1=6*x^2+3367*m ∧ ∃ r : ℤ, (m:ℤ) ∣ r^2+3) →
    let L := 24*(n:ℤ)+4
    let S := (range (n+1) ×ˢ Icc (-L) L ×ˢ Icc (-L) L).filter fun p =>
      p.2.1%6=5 ∧ p.2.2%4=3 ∧ L = 24*(p.1:ℤ)^2 + p.2.1^2 + 3*p.2.2^2
    let u := fun p : ℕ × ℤ × ℤ => (p.2.1 : ℝ)
    let v := fun p : ℕ × ℤ × ℤ => Real.sqrt 3 * (p.2.2 : ℝ)
    0 < ∑ p ∈ S, (5*(u p*v p)*Real.sqrt ((u p)^2+(v p)^2)*(u p+v p) + 2*(u p*v p)^2)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture4_R1_H1_R1.H3 := by
  intro he ho n hmod
  by_cases small : n < 33554432
  · exact finite_quadrant n small
  by_cases fac : ∃ x m : ℕ, 6*n+1=6*x^2+3367*m ∧ ∃ r : ℤ, (m:ℤ) ∣ r^2+3
  · obtain ⟨x,m,hm,hr⟩ := fac
    exact ⟨x,multiplier n x m hm hr⟩
  let L := 24*(n:ℤ)+4
  let S := (range (n+1) ×ˢ Icc (-L) L ×ˢ Icc (-L) L).filter fun p =>
    p.2.1%6=5 ∧ p.2.2%4=3 ∧ L = 24*(p.1:ℤ)^2 + p.2.1^2 + 3*p.2.2^2
  let u := fun p : ℕ × ℤ × ℤ => (p.2.1 : ℝ)
  let v := fun p : ℕ × ℤ × ℤ => Real.sqrt 3 * (p.2.2 : ℝ)
  have he' : 0 ≤ ∑ p ∈ S, (5*(u p*v p)*((u p)^2+(v p)^2) + 2*(u p*v p)^2) :=
    he n hmod (by omega) fac
  have ho' : 0 < ∑ p ∈ S, (5*(u p*v p)*Real.sqrt ((u p)^2+(v p)^2)*(u p+v p) +
      2*(u p*v p)^2) := ho n hmod (by omega) fac
  have hpos := add_pos_of_nonneg_of_pos he' ho'
  rw [← sum_add_distrib] at hpos
  by_contra hn
  apply hpos.not_ge
  apply sum_nonpos
  intro p hp
  obtain ⟨_,hu,hv,eq⟩ := mem_filter.mp hp
  have bad : u p ≤ 0 ∨ v p ≤ 0 := by
    by_cases h1 : p.2.1 ≤ 0
    · exact Or.inl (by dsimp [u]; exact_mod_cast h1)
    by_cases h2 : p.2.2 ≤ 0
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by exact_mod_cast h2))
    exact (hn ⟨p.1,p.2.1,p.2.2,by omega,hu,by omega,hv,eq⟩).elim
  have h := moment_sign (u p) (v p) bad
  dsimp only at h
  linarith only [h]

end OMA.R_OeisA160324_conjecture4_R1_H1_R1_H3_R1
