import OMAStatements.S_oeis_a393710

/-!
OEIS A393710. Counting positive triples x<y<z with x²+yz=n.

Sources for the argument
* The Left to Solve notes of thehalvo (#652882, #653587, #654928 to #656359)
  and connoranderson (#1328696, #1329117, #1331744) on the near-square
  screen, small-root constructions, square-factor scaling and exceptional cases.
* The determinant method of Green with the finite-field test of van Dijk
  and refinements of twinheterodox and mira_cairn, as presented in
  mira_cairn, rStation tenth_discriminant paper 1 v3, Appendix C.1,
  https://rstation.ai/problems/tenth_discriminant/papers/1 .
  The weighted comparison in C.2 and C.3 also motivated the argument here.

The proof uses an explicit encoding of large square roots by small ones,
a finite Euler product with weighted estimates, and a determinant over a
quadratic algebra. There is no analytic exceptional discriminant.
The finite screen splits s = k*d at min(k,d) ≤ 10000. Each periodic
mask below is checked by the kernel, including the square-residue tables.
The generated declarations b3 to b157 and q0 to q783 contain the data
and the partition of the finite calculation. They require no external files.
-/


namespace TripleRoot
open OMA.S_oeis_a393710

abbrev Triple := ℕ × ℕ × ℕ

def sol (n : ℕ) : Finset Triple :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 * t.2.2 = n))

theorem mem {n x y z : ℕ} :
    (x,y,z) ∈ sol n ↔ 0<x ∧ x<y ∧ y<z ∧ x^2+y*z=n := by
  simp only [sol, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,_⟩,hy,hz,he⟩
    exact ⟨hx,hy,hz,he⟩
  rintro ⟨hx,hy,hz,rfl⟩
  have hs : z ≤ y*z := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem block {n x y : ℕ} (hx : 0<x) (hy : x<y) (h : x^2 ≡ n [MOD y])
    (hl : x^2+y^2 < n) : ∃ z : ℕ, (x,y,z) ∈ sol n := by
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega : x^2≤n)).mp h
  have hz' : y < z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ y by omega)
    rw [← sq]
    omega
  exact ⟨z,mem.mpr ⟨hx,hy,hz',by omega⟩⟩

theorem pair {n x y z u v w : ℕ}
    (h : (x,y,z) ∈ sol n) (h' : (u,v,w) ∈ sol n)
    (hne : x≠u ∨ y≠v) : 2 ≤ a n := by
  have hn : (x,y,z) ≠ (u,v,w) := by simp;tauto
  calc
    2 = ({(x,y,z),(u,v,w)} : Finset Triple).card := by simp [hn]
    _ ≤ (sol n).card := Finset.card_le_card (by intro t ht; simp only [Finset.mem_insert,Finset.mem_singleton] at ht;rcases ht with rfl|rfl; exact h; exact h')
    _ = a n := rfl

theorem opposite {n y r : ℕ} (ho : y%2=1) (hr : ¬y ∣ r)
    (hs : r^2 ≡ n [MOD y]) (hl : 2*y^2≤n) : 2 ≤ a n := by
  have hy : 0<y := by omega
  let x := r%y
  have hx : 0<x := Nat.pos_of_ne_zero (fun h ↦ hr (Nat.dvd_of_mod_eq_zero h))
  have hx' : x<y := Nat.mod_lt _ hy
  have hh := ((Nat.mod_modEq r y).pow 2).trans hs
  change x^2 ≡ n [MOD y] at hh
  have hu : (y-x)^2 ≡ n [MOD y] := by
    refine Nat.ModEq.trans ?_ hh
    rw [Nat.modEq_iff_dvd, Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hx'.le]
    exact ⟨2*(x:ℤ)-y,by ring⟩
  obtain ⟨z,hz⟩ := block hx hx' hh (by nlinarith)
  obtain ⟨w,hw⟩ := block (by omega : 0<y-x) (by omega) hu
    (by nlinarith [Nat.sub_add_cancel hx'.le])
  exact pair hz hw (Or.inl (by omega))

theorem scale {n b : ℕ} (hb : 0<b) : a n ≤ a (n*b^2) := by
  let f : Triple → Triple := fun t ↦ (t.1*b,t.2.1*b,t.2.2*b)
  change (sol n).card ≤ (sol (n*b^2)).card
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,rfl⟩ := mem.mp h
    exact mem.mpr ⟨Nat.mul_pos hx hb,Nat.mul_lt_mul_of_pos_right hy hb,
      Nat.mul_lt_mul_of_pos_right hz hb,by dsimp [f];ring⟩
  · rintro ⟨x,y,z⟩ _ ⟨u,v,w⟩ _ h
    simp only [f,Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_right hb h.1,
      Nat.eq_of_mul_eq_mul_right hb h.2.1,Nat.eq_of_mul_eq_mul_right hb h.2.2⟩

theorem split_off (n : ℕ) (hn : 0<n) : ∃ d b : ℕ, Squarefree d ∧ 0<d ∧ 0<b ∧ n=d*b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : Squarefree n
    · exact ⟨n,1,hf,hn,by decide,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,m,rfl⟩ := hf
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hl : m < p*p*m := by
      have ht := hp.two_le
      exact lt_mul_of_one_lt_left hm (by nlinarith)
    obtain ⟨d,b,hd,hd',hb,rfl⟩ := ih _ hl hm
    exact ⟨d,p*b,hd,hd',Nat.mul_pos hp.pos hb,by ring⟩

end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

def step (d i : ℕ) := 4*d*(i+1)^2-1

theorem step_spec {d : ℕ} (hd : 0<d) (i : ℕ) :
    3 ≤ step d i ∧ step d i%4=3 ∧
    (2*d*(i+1))^2 ≡ d [MOD step d i] ∧
    (2*d*(i+1))*(2*(i+1)) ≡ 1 [MOD step d i] := by
  have hh : 1 ≤ d*(i+1)^2 := by exact Nat.mul_pos hd (by positivity)
  have he : step d i + 1 = 4*d*(i+1)^2 := by
    unfold step
    rw [Nat.sub_add_cancel (by nlinarith)]
  have hm : 4*d*(i+1)^2 ≡ 1 [MOD step d i] := by
    rw [← he,Nat.ModEq,Nat.add_mod]
    simp
  have hl : step d i+1 = 4*(d*(i+1)^2) := by rw [he];ring
  refine ⟨by omega,by omega,?_,?_⟩
  · convert hm.mul_right d using 1 <;> ring
  · convert hm using 1; ring

theorem witness {n d b y r u : ℕ} (hy : 2≤y) (hn : n=d*b^2)
    (hl : 2*y^4<n) (hr : r^2 ≡ d [MOD y]) (hu : r*u ≡ 1 [MOD y]) :
    ∃ t ∈ sol n, t.2.1=y ∨ t.2.1=y^2 := by
  by_cases h : y ∣ b
  · have hd : y^2 ∣ n := by rw [hn]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
    have ht : y^2 ≡ n [MOD y^2] :=
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
    obtain ⟨z,hz⟩ := block (by omega : 0<y) (show y<y^2 by nlinarith) ht
      (by nlinarith [Nat.pow_le_pow_right (by omega : 0<y) (by decide : 2≤4)])
    exact ⟨(y,y^2,z),hz,Or.inr rfl⟩
  have hh : 0 < (r*b)%y := by
    apply Nat.pos_of_ne_zero
    intro he
    have he' : r*b ≡ 0 [MOD y] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero he)
    have hq := (hu.mul_right b).symm.trans (show r*u*b ≡ 0 [MOD y] by
      rw [mul_right_comm]
      simpa using he'.mul_right u)
    apply h
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hq)
  have ht : ((r*b)%y)^2 ≡ n [MOD y] := by
    refine ((Nat.mod_modEq _ _).pow 2).trans ?_
    rw [mul_pow,hn]
    exact hr.mul_right _
  have hx := Nat.mod_lt (r*b) (by omega : 0<y)
  obtain ⟨z,hz⟩ := block hh hx ht
    (by nlinarith [Nat.pow_le_pow_right (by omega : 0<y) (by decide : 2≤4)])
  exact ⟨((r*b)%y,y,z),hz,Or.inl rfl⟩

theorem same_step {v y z : ℕ} (hy : y%4=3) (hz : z%4=3)
    (hh : v=y ∨ v=y^2) (hh' : v=z ∨ v=z^2) : y=z := by
  have h₁ : y^2 % 4 = 1 := by rw [Nat.pow_mod,hy]
  have h₂ : z^2 % 4 = 1 := by rw [Nat.pow_mod,hz]
  rcases hh with hh|hh <;> rcases hh' with hh'|hh'
  · omega
  · omega
  · omega
  · exact (Nat.pow_left_inj (by decide : 2≠0)).mp (by omega)

theorem fixed {d b n M T : ℕ} (hd : 0<d) (hd' : d≤M) (hn : n=d*b^2)
    (hl : 2*(4*M*T^2)^4<n) : T ≤ a n := by
  have hh : ∀ i ∈ Finset.range T, ∃ t ∈ sol n,
      t.2.1 = step d i ∨ t.2.1 = step d i ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hy,_,hr,hu⟩ := step_spec hd i
    apply witness (by omega : 2 ≤ step d i) hn _ hr hu
    have hs : step d i ≤ 4*M*T^2 := by
      apply (Nat.sub_le _ _).trans
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hi' 2)
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs _)).trans_lt hl
  choose! f hf hs using hh
  change T ≤ (sol n).card
  rw [← Finset.card_range T]
  apply Finset.card_le_card_of_injOn f hf
  intro i hi j hj he
  have hj' := hs j hj
  rw [← he] at hj'
  have hq := same_step (step_spec hd i).2.1 (step_spec hd j).2.1 (hs i hi) hj'
  have hi' := (step_spec hd i).1
  have hj'' := (step_spec hd j).1
  unfold step at hq hi' hj''
  have h₁ : 4*d*(i+1)^2 = 4*d*(j+1)^2 := by omega
  have h₂ := Nat.eq_of_mul_eq_mul_left (show 0<4*d by omega) h₁
  exact Nat.succ.inj ((Nat.pow_left_inj (by decide : 2≠0)).mp h₂)

theorem growth (h : ∀ T : ℕ, ∃ M : ℕ, ∀ d : ℕ, M<d → Squarefree d → T<a d) :
    ∀ T : ℕ, {n : ℕ | a n = T}.Finite := by
  intro T
  obtain ⟨M,hM⟩ := h T
  apply (Set.finite_Iic (2*(4*M*(T+1)^2)^4)).subset
  intro n hn
  change a n=T at hn
  change n ≤ _
  by_contra! hbig
  obtain ⟨d,b,hs,hd,hb,he⟩ := split_off n (by omega)
  rcases le_or_gt d M with hl|hl
  · have := fixed hd hl he hbig
    omega
  have hh := (hM d hl hs).trans_le (scale hb)
  rw [← he] at hh
  omega

end TripleRoot

namespace TripleRoot

theorem approximation {m r : ℤ} {B : ℝ} (hb : 0<B) (hm : B<(m:ℝ)) :
    ∃ k j : ℤ, 0<k ∧ IsCoprime j k ∧
      (k:ℝ) ≤ Real.sqrt ((m:ℝ)/B) ∧
      ((k:ℝ)*r-j*m)^2 ≤ (m:ℝ)*B := by
  let Q := Real.sqrt ((m:ℝ)/B)
  have hm' : 0<(m:ℝ) := hb.trans hm
  have hs : Q^2=(m:ℝ)/B := Real.sq_sqrt (by positivity)
  have hq : 1≤Q := Real.one_le_sqrt.mpr (by rw [le_div_iff₀ hb,one_mul]; exact hm.le)
  have hf : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr hq
  obtain ⟨q,hq',hd⟩ := Real.exists_rat_abs_sub_le_and_den_le ((r:ℝ)/m) hf
  have hden : 0<(q.den:ℝ) := by exact_mod_cast q.pos
  refine ⟨q.den,q.num,by exact_mod_cast q.pos,
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced),?_,?_⟩
  · push_cast
    exact (show (q.den:ℝ) ≤ (⌊Q⌋₊:ℝ) by exact_mod_cast hd).trans (Nat.floor_le (by linarith))
  push_cast
  let d := (⌊Q⌋₊:ℝ)+1
  have hdp : 0<d := by unfold d;positivity
  have ha : |(q.den:ℝ)*r-q.num*m| ≤ (m:ℝ)/d := by
    rw [Rat.cast_def] at hq'
    calc
      _ = |(r:ℝ)/m-(q.num:ℝ)/q.den| * ((m:ℝ)*q.den) := by
        rw [← abs_of_pos (mul_pos hm' hden),← abs_mul]
        congr 1
        field_simp
      _ ≤ (1 / (d*q.den)) * ((m:ℝ)*q.den) :=
        mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by field_simp
  have hq0 : 0<Q := by linarith
  have hh := ha.trans (div_le_div_of_nonneg_left hm'.le hq0 (Nat.lt_floor_add_one Q).le)
  calc
    _ = |(q.den:ℝ)*r-q.num*m|^2 := (sq_abs _).symm
    _ ≤ ((m:ℝ)/Q)^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ = _ := by rw [div_pow,hs];field_simp

structure Record (n m r a v k u : ℤ) : Prop where
  modpos : 0 < m
  repr : 0≤r ∧ r < m
  pos : 0<a
  root : 0≤v ∧ v<a ∧ a ∣ v^2-n
  cong : a ∣ k*v+u
  size : |u^2-n*k^2| = a*m
  data : ∃ c h l : ℤ, c≠0 ∧ u^2-n*k^2=c*m ∧
    c*h=u*v+n*k ∧ c*l=k*v+u ∧ u*l-k*h=m ∧ m ∣ u-k*r ∧ m ∣ h-l*r

theorem restore {n m r a v k u M R : ℤ}
    (h : Record n m r a v k u) (g : Record n M R a v k u) :
    m=M ∧ r=R := by
  have hm := mul_left_cancel₀ h.pos.ne' (h.size.symm.trans g.size)
  subst M
  have hp := h.modpos
  obtain ⟨c,h₁,l,hc,he,hh,hl,hd,hu,hv⟩ := h.data
  obtain ⟨d,h₂,L,_,he',hh',hl',_,hu',hv'⟩ := g.data
  have hcd := mul_right_cancel₀ hp.ne' (he.symm.trans he')
  subst d
  have hlL := mul_left_cancel₀ hc (hl.trans hl'.symm)
  subst L
  have hhe := mul_left_cancel₀ hc (hh.trans hh'.symm)
  subst h₂
  obtain ⟨t,ht⟩ := hu
  obtain ⟨s,hs⟩ := hv
  have hb : t*l-k*s=1 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination -l*ht+k*hs+hd
  have he₁ := dvd_sub (show m ∣ u-k*r from ⟨t,ht⟩) hu'
  have he₂ := dvd_sub (show m ∣ h₁-l*r from ⟨s,hs⟩) hv'
  have he₃ := dvd_sub (dvd_mul_of_dvd_right he₂ t) (dvd_mul_of_dvd_right he₁ s)
  rw [show t*(h₁-l*r-(h₁-l*R))-s*(u-k*r-(u-k*R))=R-r by
    linear_combination (R-r)*hb] at he₃
  have rr := h.repr
  have rs := g.repr
  have heq := Int.ModEq.symm (Int.modEq_iff_dvd.mpr he₃)
  unfold Int.ModEq at heq
  rw [Int.emod_eq_of_lt rs.1 rs.2,Int.emod_eq_of_lt rr.1 rr.2] at heq
  exact ⟨rfl,heq.symm⟩
end TripleRoot

namespace TripleRoot

theorem reduce_lattice {n m r j k u : ℤ} (hm : 0 < m) (hr : 0≤r ∧ r < m)
    (hr' : m ∣ r^2-n) (hp : IsCoprime j k) (hu : u=k*r-j*m)
    (hne : u^2≠n*k^2) :
    ∃ a v : ℤ, Record n m r a v k u := by
  obtain ⟨f,hf⟩ := hr'
  obtain ⟨P,Q,hpq⟩ := hp
  let c := k^2*f-2*k*r*j+j^2*m
  have hc : u^2-n*k^2=c*m := by
    rw [hu]
    unfold c
    linear_combination k^2*hf
  have hcn : c≠0 := by
    intro hz
    rw [hz,zero_mul] at hc
    exact hne (sub_eq_zero.mp hc)
  let a := |c|
  have ha : 0<a := abs_pos.mpr hcn
  let l₀ := -P
  let h₀ := l₀*r-Q*m
  let v₀ := k*l₀*f+(-k*Q-j*l₀)*r+j*Q*m
  have hd₀ : u*l₀-k*h₀=m := by
    rw [hu]
    unfold h₀ l₀
    linear_combination m*hpq
  have hv₀ : u*h₀-n*k*l₀=v₀*m := by
    rw [hu]
    unfold h₀ v₀
    linear_combination k*l₀*hf
  let v := v₀%a
  obtain ⟨t,ht⟩ : c ∣ v₀-v := by
    have hs : c ∣ a := by simp [a]
    exact dvd_trans hs ⟨v₀/a,by unfold v; linarith [Int.emod_add_mul_ediv v₀ a]⟩
  let h := h₀-t*u
  let l := l₀-t*k
  have hl : h=l*r+(-Q+t*j)*m := by
    unfold h l h₀
    rw [hu]
    ring
  have hv : u*h-n*k*l=v*m := by
    unfold h l
    linear_combination hv₀-t*hc+m*ht
  have hd : u*l-k*h=m := by
    unfold h l
    linear_combination hd₀
  have hv' : h^2-n*l^2=(l^2*f+2*l*r*(-Q+t*j)+(-Q+t*j)^2*m)*m := by
    rw [hl]
    linear_combination l^2*hf
  have he : v^2-n=c*(l^2*f+2*l*r*(-Q+t*j)+(-Q+t*j)^2*m) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hm.ne')
    calc
      _ = (v*m)^2-n*m^2 := by ring
      _ = (u^2-n*k^2)*(h^2-n*l^2) := by
        rw [← hv,← hd]
        ring
      _ = _ := by rw [hc,hv']; ring
  have hs : a ∣ c := by simp [a]
  have h₁ : c*h=u*v+n*k := by
    apply mul_right_cancel₀ hm.ne'
    linear_combination -h*hc+u*hv+n*k*hd
  have h₂ : c*l=k*v+u := by
    apply mul_right_cancel₀ hm.ne'
    linear_combination -l*hc+k*hv+u*hd
  refine ⟨a,v,hm,hr,ha,⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha,?_⟩,
    ?_,?_,c,h,l,hcn,hc,h₁,h₂,hd,?_,?_⟩
  · rw [he]
    exact dvd_mul_of_dvd_left hs _
  · rw [← h₂]
    exact dvd_mul_of_dvd_left hs _
  · rw [hc, abs_mul, abs_of_pos hm]
  · exact ⟨-j,by rw [hu];ring⟩
  · exact ⟨-Q+t*j,by rw [hl];ring⟩

theorem encode {n m r : ℤ} {B : ℝ} (hb : 0<B) (hb' : B^2=n)
    (hs : ∀ u k : ℤ, 0<k → u^2≠n*k^2) (hm : B<(m:ℝ)) (hr : 0≤r ∧ r < m)
    (hr' : m ∣ r^2-n) :
    ∃ a v k u : ℤ, Record n m r a v k u ∧ (a:ℝ) ≤ B ∧ 0<k ∧
      (k:ℝ) ≤ Real.sqrt ((m:ℝ)/B) := by
  obtain ⟨k,j,hk,hkj,hk',h₁⟩ := approximation (r:=r) hb hm
  let u := k*r-j*m
  have hm' : 0 < (m:ℝ) := hb.trans hm
  obtain ⟨a,v,ht⟩ := reduce_lattice (by exact_mod_cast hm') hr hr' hkj rfl (hs u k hk)
  refine ⟨a,v,k,u,ht,?_,hk,hk'⟩
  have hu : (u:ℝ)^2 ≤ (m:ℝ)*B := by
    unfold u;push_cast;exact h₁
  have h₂ : (n:ℝ)*(k:ℝ)^2 ≤ (m:ℝ)*B := by
    have hv := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)) hk' 2
    rw [Real.sq_sqrt (by positivity)] at hv
    rw [← hb']
    calc
      _ ≤ B^2*((m:ℝ)/B) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by field_simp
  have h₃ : 0 ≤ (n:ℝ)*(k:ℝ)^2 := by rw [← hb'];positivity
  have h₄ : |(u:ℝ)^2-(n:ℝ)*(k:ℝ)^2| = (a:ℝ)*m := by exact_mod_cast ht.size
  apply le_of_mul_le_mul_right _ hm'
  rw [← h₄,abs_le]
  constructor <;> nlinarith
end TripleRoot

namespace TripleRoot

theorem segment {a c : ℤ} (ha : 0<a) {L U : ℝ} (hLU : L≤U)
    (S : Finset ℤ) (hS : ∀ z ∈ S, L≤(z:ℝ) ∧ (z:ℝ)≤U ∧ a ∣ z+c) :
    (S.card:ℝ) ≤ 1+(U-L)/a := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hu : 0≤(U-L)/a := div_nonneg (by linarith) ha'.le
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp;linarith
  let b := S.min' hn
  let f := fun z : ℤ ↦ (z-b)/a
  have hb := hS b (S.min'_mem hn)
  have hf : ∀ z ∈ S, f z * a = z-b := by
    intro z hz
    apply Int.ediv_mul_cancel
    simpa using dvd_sub (hS z hz).2.2 hb.2.2
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy he
    have he' := hf x hx
    rw [he,hf y hy] at he'
    omega
  have hz : ∀ z ∈ S, f z ∈ Finset.Icc 0 ⌊(U-L)/a⌋ := by
    intro z hz
    have ht := hf z hz
    refine Finset.mem_Icc.mpr ⟨?_,Int.le_floor.mpr ((le_div_iff₀ ha').mpr ?_)⟩
    · apply le_of_mul_le_mul_right _ ha
      rw [zero_mul,ht]
      exact sub_nonneg.mpr (S.min'_le z hz)
    rw [← Int.cast_mul,ht,Int.cast_sub]
    linarith [hb.1,(hS z hz).2.1]
  have hl := Finset.card_le_card_of_injOn f hz hi
  rw [Int.card_Icc,sub_zero] at hl
  have hr : 0≤⌊(U-L)/a⌋ := Int.floor_nonneg.mpr hu
  have ht : (S.card:ℤ) ≤ ⌊(U-L)/a⌋+1 := by omega
  have hw := (show ((S.card:ℤ):ℝ) ≤ ((⌊(U-L)/a⌋+1:ℤ):ℝ) by exact_mod_cast ht)
  push_cast at hw
  linarith [Int.floor_le ((U-L)/a)]

theorem abs_segment {a c : ℤ} (ha : 0<a) {L U : ℝ} (hLU : L≤U)
    (S : Finset ℤ) (hS : ∀ z ∈ S, L≤|(z:ℝ)| ∧ |(z:ℝ)|≤U ∧ a ∣ z+c) :
    (S.card:ℝ) ≤ 2+2*(U-L)/a := by
  have hp := segment (c:=c) ha hLU (S.filter (0≤·)) (by
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    have h := hS z hz
    rwa [abs_of_nonneg (by exact_mod_cast he : 0≤(z:ℝ))] at h)
  have hn := segment (c:=c) ha (neg_le_neg hLU) (S.filter (¬0≤·)) (by
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    have h := hS z hz
    rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge he) : (z:ℝ)≤0)] at h
    exact ⟨by linarith [h.2.1],by linarith [h.1],h.2.2⟩)
  have hh := Finset.card_filter_add_card_filter_not (s:=S) (0≤·)
  rw [← hh,Nat.cast_add]
  apply (add_le_add hp hn).trans
  exact le_of_eq (by ring)

theorem band {a c : ℤ} (ha : 0<a) {B X q : ℝ} (hB : 0<B) (hX : 0<X)
    (hq : 0<q) (S : Finset ℤ)
    (hS : ∀ z ∈ S, |(z:ℝ)^2-(B*q)^2|≤(a:ℝ)*X ∧ a ∣ z+c) :
    (S.card:ℝ) ≤ 2 + (if q ≤ Real.sqrt ((a:ℝ)*X)/B then
      3*Real.sqrt ((a:ℝ)*X)/a else (3*X/B)/q) := by
  have hp : 0<(a:ℝ) := by exact_mod_cast ha
  split
  next he =>
    have he' := (le_div_iff₀ hB).mp he
    have hd := Real.sq_sqrt (mul_pos hp hX).le
    have hu := pow_le_pow_left₀ (mul_pos hq hB).le he' 2
    have hhh : 0 ≤ 3*Real.sqrt ((a:ℝ)*X)/2 := by positivity
    apply (abs_segment (c:=c) ha hhh S (by
      intro z hz
      have h := abs_le.mp (hS z hz).1
      refine ⟨abs_nonneg _,?_,(hS z hz).2⟩
      apply le_of_sq_le_sq _ hhh
      rw [sq_abs]
      nlinarith only [hu,h.2,hd,mul_pos hp hX])).trans
    exact le_of_eq (by ring)
  next _ =>
    let t := B*q
    have ht : 0<t := mul_pos hB hq
    let A := (a:ℝ)*X
    have hA : 0<A := mul_pos hp hX
    have hl : t-A/t ≤ t+A/(2*t) := by
      linarith [div_pos hA ht,div_pos hA (show 0<2*t by positivity)]
    apply (abs_segment (c:=c) ha hl S (by
      intro z hz
      have h : -A≤(z:ℝ)^2-t^2 ∧ (z:ℝ)^2-t^2≤A := abs_le.mp (hS z hz).1
      refine ⟨?_,?_,(hS z hz).2⟩
      · rw [sub_le_comm, le_div_iff₀ ht]
        rcases le_total |(z:ℝ)| t with hle|hle
        · nlinarith only [mul_le_mul_of_nonneg_left hle (abs_nonneg (z:ℝ)),sq_abs (z:ℝ),h.1]
        · nlinarith [mul_le_mul_of_nonneg_right hle ht.le]
      · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
        nlinarith only [sq_nonneg (|(z:ℝ)|-t),sq_abs (z:ℝ),h.2])).trans
    apply le_of_eq
    unfold A t
    field_simp
    ring
end TripleRoot

namespace TripleRoot

open Finset Real

theorem tail_aux {J : ℝ} (hj : 0<J) (n : ℕ) (h : J<(n:ℝ)) :
    (∑ k ∈ Icc 1 n, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) ≤ 1+log n-log J := by
  induction n with
  | zero => simp at h;linarith
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), if_pos h]
    push_cast at h ⊢
    rcases lt_or_ge J (n:ℝ) with hn|hn
    · have hp := hj.trans hn
      have hu := log_le_sub_one_of_pos (div_pos hp (show 0 < (n:ℝ)+1 by positivity))
      rw [log_div hp.ne' (by positivity),
        show (n:ℝ)/((n:ℝ)+1)-1 = -((n:ℝ)+1)⁻¹ by field_simp;ring] at hu
      linarith [ih hn]
    · have hz : (∑ k ∈ Icc 1 n, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hle : (i:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hi).2
        exact if_neg (not_lt.mpr (hle.trans hn))
      have hm : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      linarith [log_le_log hj h.le]

theorem tail_harmonic {J Q : ℝ} (hj : 0<J) (hh : J≤Q) :
    (∑ k ∈ Icc 1 ⌊Q⌋₊, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) ≤ 1+log Q-log J := by
  rcases lt_or_ge J (⌊Q⌋₊:ℝ) with h|h
  · exact (tail_aux hj _ h).trans (by
      linarith [log_le_log (hj.trans h) (Nat.floor_le (hj.le.trans hh))])
  rw [sum_eq_zero (by
    intro i hi
    have hle : (i:ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast (mem_Icc.mp hi).2
    exact if_neg (not_lt.mpr (hle.trans h)))]
  linarith [log_le_log hj hh]

theorem sum_bound {Q J C L : ℝ} (hJ : 0<J) (hQ : J≤Q) (hC : 0≤C) (hL : 0≤L) :
    (∑ k ∈ Icc 1 ⌊Q⌋₊, (2 + if (k:ℝ)≤J then C else L/k)) ≤
      2*Q + C*J + L*(1+log Q-log J) := by
  let S := Icc 1 ⌊Q⌋₊
  have hf : (S.filter (fun k : ℕ ↦ (k:ℝ)≤J)).card ≤ ⌊J⌋₊ := by
    have hh : S.filter (fun k : ℕ ↦ (k:ℝ)≤J) ⊆ Icc 1 ⌊J⌋₊ := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,Nat.le_floor h₂⟩
    simpa using card_le_card hh
  have hh : (∑ k ∈ S, if (k:ℝ)≤J then (1:ℝ) else 0) ≤ J := by
    rw [sum_boole]
    exact (Nat.cast_le.mpr hf).trans (Nat.floor_le hJ.le)
  have he : (∑ _k ∈ S, (2:ℝ)) ≤ 2*Q := by
    simp [S]
    nlinarith [Nat.floor_le (hJ.le.trans hQ)]
  have h : (∑ k ∈ S, (2 + if (k:ℝ)≤J then C else L/k)) =
      (∑ _k ∈ S, (2:ℝ)) + C*(∑ k ∈ S, if (k:ℝ)≤J then (1:ℝ) else 0)
        + L*(∑ k ∈ S, if J<(k:ℝ) then (k:ℝ)⁻¹ else 0) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hk : (k:ℝ)≤J
    · simp [hk,not_lt.mpr hk]
    · simp [hk,lt_of_not_ge hk,div_eq_mul_inv]
  exact h.le.trans (add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hh hC))
    (mul_le_mul_of_nonneg_left (tail_harmonic hJ hQ) hL))

theorem band_sum {a B X : ℝ} (ha : 1≤a) (hab : a≤B) (hbx : B≤X) :
    (∑ k ∈ Icc 1 ⌊√(X/B)⌋₊, (2 + if (k:ℝ)≤√(a*X)/B then 3*√(a*X)/a else (3*X/B)/k))
      ≤ 2*√(X/B)+3*(2+log B/2)*X/B := by
  have ha' : 0<a := by linarith
  have hb : 0<B := ha'.trans_le hab
  have hx : 0<X := hb.trans_le hbx
  have hj : √(a*X)/B ≤ √(X/B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    exact hab
  apply (sum_bound (by positivity) hj (by positivity) (by positivity)).trans
  have he : 3*√(a*X)/a * (√(a*X)/B) = 3*X/B := by
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [he,log_sqrt (by positivity),log_div (by positivity) hb.ne',
    log_div (by positivity) hb.ne',log_sqrt (by positivity),log_mul ha'.ne' hx.ne']
  have hu := mul_nonneg (div_pos hx hb).le (log_nonneg ha)
  field_simp at hu ⊢;linarith
end TripleRoot

namespace TripleRoot
open Finset Real
abbrev Point := ℤ × ℤ

noncomputable def grid (n : ℤ) (X : ℝ) : Finset Point :=
  ((Icc 1 ⌊X⌋) ×ˢ Icc 0 ⌊X⌋).filter
    fun z ↦ z.2 < z.1 ∧ z.1 ∣ z.2^2-n

theorem mem_grid {n m r : ℤ} {X : ℝ} : (m,r) ∈ grid n X ↔
    0 < m ∧ (m:ℝ) ≤ X ∧ (0 ≤ r ∧ r < m) ∧ m ∣ r^2-n := by
  simp only [grid,mem_filter,mem_product,mem_Icc]
  rw [Int.le_floor (z:=m)]
  constructor
  · rintro ⟨⟨⟨hm,hb⟩,⟨hr,_⟩⟩,hl,hd⟩
    exact ⟨hm,hb,⟨hr,hl⟩,hd⟩
  · rintro ⟨hm,hb,⟨hr,hl⟩,hd⟩
    exact ⟨⟨⟨hm,hb⟩,hr,hl.le.trans (Int.le_floor.mpr hb)⟩,hl,hd⟩

theorem each_band {n a v : ℤ} {B X : ℝ} (ha : 0<a) (hb : 0<B) (hX : 0<X)
    (he : B^2=n) {j : ℕ} (hj : 0<j)
    (S : Finset Point) (U : Point → ℤ)
    (hh : ∀ p ∈ S, Record n p.1 p.2 a v j (U p) ∧ (p.1:ℝ)≤X) :
    (S.card:ℝ) ≤ 2+(if (j:ℝ)≤√((a:ℝ)*X)/B then
      3*√((a:ℝ)*X)/a else (3*X/B)/j) := by
  have hi : Set.InjOn U ↑S := by
    rintro ⟨m,r⟩ h ⟨M,R⟩ h' hu
    have hw := (hh _ h').1
    rw [← hu] at hw
    obtain ⟨h₁,h₂⟩ := restore (hh _ h).1 hw
    exact Prod.ext h₁ h₂
  rw [← Finset.card_image_of_injOn hi]
  apply band (c:=(j:ℤ)*v) ha hb hX (by exact_mod_cast hj)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hr,hx⟩ := hh _ hp
  have hs := hr.size
  rw [mul_pow,he]
  refine ⟨?_,by rw [add_comm];exact hr.cong⟩
  have hs' : |(U p:ℝ)^2-(n:ℝ)*(j:ℝ)^2| = (a:ℝ)*p.1 := by exact_mod_cast hs
  rw [hs']
  exact mul_le_mul_of_nonneg_left hx (by exact_mod_cast ha.le)

theorem each_root {n a v : ℤ} {B X : ℝ} (ha : 0<a) (hab : (a:ℝ)≤B) (hX : B≤X)
    (he : B^2=n) (S : Finset Point) (K U : Point → ℤ)
    (hh : ∀ p ∈ S, Record n p.1 p.2 a v (K p) (U p) ∧
       (p.1:ℝ)≤X ∧ 0<K p ∧ (K p:ℝ)≤√(X/B)) :
    (S.card:ℝ) ≤ 2*√(X/B)+3*(2+log B/2)*X/B := by
  have h₁ : 1≤(a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have hb : 0<B := by linarith
  let f := fun p ↦ (K p).toNat
  have hf : ∀ p ∈ S, f p ∈ Icc 1 ⌊√(X/B)⌋₊ := by
    intro p hp
    obtain ⟨_,_,hk,hh'⟩ := hh _ hp
    unfold f
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    exact le_trans (le_of_eq (by exact_mod_cast (Int.toNat_of_nonneg hk.le))) hh'
  apply le_trans _ (band_sum h₁ hab hX)
  have hh' := Finset.sum_fiberwise_of_maps_to hf (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh'
  rw [← hh']
  apply sum_le_sum
  intro j hj
  apply each_band ha hb (hb.trans_le hX) he (mem_Icc.mp hj).1 _ U
  intro p hp
  obtain ⟨hp,hj'⟩ := mem_filter.mp hp
  obtain ⟨h,hx,hk,_⟩ := hh p hp
  unfold f at hj'
  rw [show (j:ℤ)=K p by omega]
  exact ⟨h,hx⟩

theorem count_large {n : ℤ} {B X : ℝ} (hb : 0<B) (he : B^2=n)
    (hs : ∀ u k : ℤ, 0<k → u^2≠n*k^2) (hX : B≤X)
    (S : Finset Point) (hh : ∀ p ∈ S, p ∈ grid n X ∧ B<(p.1:ℝ)) :
    (S.card:ℝ) ≤ ((grid n B).card:ℝ) * (2*√(X/B)+3*(2+log B/2)*X/B) := by
  have hx : ∀ p ∈ S, ∃ a v k u : ℤ, Record n p.1 p.2 a v k u ∧
      (a:ℝ) ≤ B ∧ 0<k ∧ (k:ℝ) ≤ √((p.1:ℝ)/B) := by
    intro p hp
    obtain ⟨h,h'⟩ := hh p hp
    obtain ⟨_,_,hr,hd⟩ := mem_grid.mp h
    exact encode hb he hs h' hr hd
  choose! A V K U h using hx
  let f := fun p ↦ (A p,V p)
  have hf : ∀ p ∈ S, f p ∈ grid n B := by
    intro p hp
    obtain ⟨hr,ha,_,_⟩ := h p hp
    exact mem_grid.mpr ⟨hr.pos,ha,⟨hr.root.1,hr.root.2.1⟩,hr.root.2.2⟩
  have hcf := Finset.sum_fiberwise_of_maps_to hf (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hcf
  rw [← hcf,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨a,v⟩ hav
  obtain ⟨ha,hab,_,_⟩ := mem_grid.mp hav
  apply each_root (v:=v) ha hab hX he _ K U
  intro p hp
  obtain ⟨hps,hp'⟩ := mem_filter.mp hp
  change (A p,V p)=(a,v) at hp'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
  have ht := (mem_grid.mp (hh p hps).1).2.1
  obtain ⟨hr,_,hk,hk'⟩ := h p hps
  exact ⟨hr,ht,hk,hk'.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht hb.le))⟩

theorem root_mean {n : ℤ} {B X t : ℝ} (hb : 0<B) (he : B^2=n)
    (hs : ∀ u k : ℤ, 0<k → u^2≠n*k^2) (hX : B≤X)
    (ht : 9+(3:ℝ)/2*log B ≤ t) :
    ((grid n X).card:ℝ) ≤ ((grid n B).card:ℝ)*t*X/B := by
  have hbig := count_large hb he hs hX ((grid n X).filter (fun p ↦ B<(p.1:ℝ)))
    (fun _ hp ↦ mem_filter.mp hp)
  have hsm : ((grid n X).filter (fun p ↦ ¬B<(p.1:ℝ))) ⊆ grid n B := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    obtain ⟨hm,_,hr,hd⟩ := mem_grid.mp hm
    exact mem_grid.mpr ⟨hm,le_of_not_gt hl,hr,hd⟩
  have hq : 1 ≤ X/B := (le_div_iff₀ hb).mpr (by simpa using hX)
  have hq' : √(X/B) ≤ X/B := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  have haux : (2*√(X/B)+3*(2+log B/2)*X/B)+1 ≤ t*X/B := by
    have ht' := mul_le_mul_of_nonneg_right ht (show 0≤X/B by linarith)
    rw [show t*X/B=t*(X/B) by ring,
        show 3*(2+log B/2)*X/B=3*(2+log B/2)*(X/B) by ring]
    linarith
  have hcap := card_le_card hsm
  rw [← Finset.card_filter_add_card_filter_not (s:=grid n X) (fun p ↦ B<(p.1:ℝ)),
    Nat.cast_add]
  apply (add_le_add hbig (Nat.cast_le.mpr hcap)).trans
  rw [← mul_add_one, show ((grid n B).card:ℝ)*t*X/B = ((grid n B).card:ℝ)*(t*X/B) by ring]
  exact mul_le_mul_of_nonneg_left haux (by positivity)
end TripleRoot

namespace TripleRoot
open Finset

theorem sqfree_dvd {n : ℕ} (hn : Squarefree n) {u : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) ∣ u) : (n:ℤ) ∣ u := by
  rw [Int.natCast_dvd]
  by_cases he : u.natAbs=0
  · simp [he]
  have hi : n.primeFactors ⊆ u.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp (h p hp hd),he⟩
  calc
    n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ∣ ∏ p ∈ u.natAbs.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hi
    _ ∣ u.natAbs := Nat.prod_primeFactors_dvd _

theorem cancelprime {n p : ℕ} (hn : Squarefree n) (hp : p.Prime) (hd : p ∣ n)
    {a x : ℤ} (he : a^2+x^2=n) : ¬ (p:ℤ) ∣ a := by
  intro ha
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have ht : (p:ℤ) ∣ x^2 := by
    rw [show x^2=(n:ℤ)-a^2 by linarith]
    exact dvd_sub (Int.ofNat_dvd.mpr hd) (ha.trans (dvd_pow_self a (by decide : 2≠0)))
  have hx := hp'.dvd_of_dvd_pow ht
  have hu : (p:ℤ)*p ∣ (n:ℤ) := by
    rw [← he,sq,sq]
    exact dvd_add (mul_dvd_mul ha ha) (mul_dvd_mul hx hx)
  exact Nat.squarefree_iff_prime_squarefree.mp hn p hp (by exact_mod_cast hu)

theorem det_factor {n p : ℕ} (hd : p ∣ n) {a x b y : ℤ}
    (ha : a^2+x^2=n) (hb : b^2+y^2=n) :
    (p:ℤ) ∣ (x*b-y*a)*(x*b+y*a) := by
  apply dvd_trans (Int.ofNat_dvd.mpr hd)
  exact ⟨b^2-a^2,by linear_combination b^2*ha-a^2*hb⟩

theorem det_mod {n : ℕ} (hn : Squarefree n) {a x b y c z : ℤ}
    (ha : a^2+x^2=n) (hb : b^2+y^2=n) (hc : c^2+z^2=n)
    (hg : Int.gcd n (x*c-z*a) = Int.gcd n (y*c-z*b)) :
    (n:ℤ) ∣ x*b-y*a := by
  apply sqfree_dvd hn
  intro p hp hd
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he : (p:ℤ) ∣ x*c-z*a ↔ (p:ℤ) ∣ y*c-z*b := by
    constructor
    · intro ht
      have hh := Int.dvd_coe_gcd (Int.ofNat_dvd.mpr hd) ht
      rw [hg] at hh
      exact hh.trans (Int.gcd_dvd_right ..)
    · intro ht
      have hh := Int.dvd_coe_gcd (Int.ofNat_dvd.mpr hd) ht
      rw [← hg] at hh
      exact hh.trans (Int.gcd_dvd_right ..)
  have hd' : (p:ℤ) ∣ (x*b-y*a)*c := by
    by_cases h : (p:ℤ) ∣ x*c-z*a
    · rw [show (x*b-y*a)*c = (x*c-z*a)*b-(y*c-z*b)*a by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (he.mp h) _)
    · have hu := (hp'.dvd_or_dvd (det_factor hd ha hc)).resolve_left h
      have hv := (hp'.dvd_or_dvd (det_factor hd hb hc)).resolve_left (mt he.mpr h)
      rw [show (x*b-y*a)*c = (x*c+z*a)*b-(y*c+z*b)*a by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
  exact (hp'.dvd_or_dvd hd').resolve_right (cancelprime hn hp hd hc)

theorem det_inj {n : ℕ} (hn : Squarefree n) {a x b y c z : ℤ}
    (ha : a^2+x^2=n) (hb : b^2+y^2=n) (hc : c^2+z^2=n)
    (h₁ : 0<a) (h₂ : 0<b) (hx : 2*|x|≤a) (hy : 2*|y|≤b)
    (hg : Int.gcd n (x*c-z*a) = Int.gcd n (y*c-z*b)) :
    a=b ∧ x=y := by
  have hd := det_mod hn ha hb hc hg
  have ht : a*b ≤ (n:ℤ) := by nlinarith [sq_nonneg (a-b)]
  have hx' : 2*|x*b|≤a*b := by
    rw [abs_mul,abs_of_pos h₂]
    nlinarith [mul_le_mul_of_nonneg_right hx h₂.le]
  have hy' : 2*|y*a|≤a*b := by
    rw [abs_mul,abs_of_pos h₁]
    nlinarith [mul_le_mul_of_nonneg_right hy h₁.le]
  have hlu : |x*b-y*a| < (n:ℤ) := by
    by_cases he : a*b=(n:ℤ)
    · have hz : x=0 := by nlinarith [sq_nonneg (a-b)]
      have hw : y=0 := by nlinarith [sq_nonneg (a-b)]
      rw [hz,hw]
      simp
      exact Nat.pos_of_ne_zero hn.ne_zero
    · linarith [lt_of_le_of_ne ht he,abs_sub (x*b) (y*a)]
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast, ← Nat.cast_lt (α:=ℤ), Int.natCast_natAbs]; exact hlu)
  have he : (n:ℤ)*(b^2-a^2)=0 := by
    linear_combination (x*b+y*a)*hz-b^2*ha+a^2*hb
  have hh := (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn.ne_zero)
  have hab : a=b := by nlinarith
  subst b
  exact ⟨rfl,mul_right_cancel₀ h₁.ne' (sub_eq_zero.mp hz)⟩
end TripleRoot

namespace TripleRoot
open Finset OMA.S_oeis_a393710

theorem dual {n : ℕ} (hn : n≠0) (S : Finset Point) (f : Point → ℕ)
    (hd : ∀ p ∈ S, f p ∣ n) (hi : Set.InjOn f ↑S)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, f p * f q ≠ n) :
    2*S.card≤n.divisors.card := by
  let g : Point × Bool → ℕ := fun t ↦ if t.2 then f t.1 else n/f t.1
  have hr : ∀ p ∈ S, f p*(n/f p)=n := fun p hp ↦ Nat.mul_div_cancel' (hd p hp)
  have h : (S ×ˢ (univ : Finset Bool)).card ≤ n.divisors.card := by
    apply card_le_card_of_injOn g
    · rintro ⟨p,b⟩ ht
      have hp := (mem_product.mp ht).1
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hn⟩
      cases b
      · exact ⟨f p,by simpa [g,mul_comm] using (hr p hp).symm⟩
      · exact hd p hp
    rintro ⟨p,b⟩ hp ⟨q,c⟩ hq he
    have hp' := (mem_product.mp hp).1
    have hq' := (mem_product.mp hq).1
    cases b <;> cases c <;> simp only [g,Bool.false_eq_true,if_false,if_true] at he
    · have hh := Nat.div_div_self (hd p hp') hn
      rw [he,Nat.div_div_self (hd q hq') hn] at hh
      exact Prod.ext (hi hp' hq' hh.symm) rfl
    · exact False.elim (hsep p hp' q hq' (by rw [← he,hr p hp']))
    · exact False.elim (hsep q hq' p hp' (by rw [he,hr q hq']))
    · exact Prod.ext (hi hp' hq' he) rfl
  simpa [mul_comm] using h

theorem zero_half {n : ℕ} (hn : 1<n) (hs : Squarefree n) {B : ℝ} (he : B^2=n)
    (S : Finset Point) (hS : ∀ p ∈ S, p ∈ grid n B ∧ p.2=0) :
    2*S.card ≤ n.divisors.card := by
  let f := fun p : Point ↦ p.1.toNat
  have hv : ∀ p ∈ S, (f p:ℤ)=p.1 ∧ f p ∣ n ∧ (f p)^2<n := by
    rintro ⟨m,r⟩ hh
    obtain ⟨hh,hz⟩ := hS _ hh
    obtain ⟨hm,hb,_,hd⟩ := mem_grid.mp hh
    change r=0 at hz
    subst r
    have h : (m.toNat:ℤ)=m := Int.toNat_of_nonneg hm.le
    have h' : m.toNat ∣ n := by
      rw [← Int.ofNat_dvd,h]
      simpa using hd
    have ht : (m.toNat:ℝ) ≤ B := by
      exact le_trans (le_of_eq (by exact_mod_cast h)) hb
    have ht' : m.toNat^2 ≤ n := by
      exact_mod_cast ((pow_le_pow_left₀ (by positivity) ht 2).trans he.le)
    have hw : m.toNat^2 ≠ n := by
      intro hw
      have hf : Squarefree (m.toNat^2) := hw.symm ▸ hs
      have hne : m.toNat ≠ 1 := by intro he';rw [he'] at hw;norm_num at hw;omega
      exact absurd ((Nat.squarefree_pow_iff hne (by decide : 2≠0)).mp hf).2 (by decide)
    exact ⟨h,h',lt_of_le_of_ne ht' hw⟩
  apply dual hs.ne_zero S f (fun p hp ↦ (hv p hp).2.1)
  · intro p hp q hq he'
    have hh := (hv p hp).1
    rw [he',(hv q hq).1] at hh
    exact Prod.ext hh.symm ((hS p hp).2.trans (hS q hq).2.symm)
  · intro p hp q hq h
    have := (hv p hp).2.2
    have := (hv q hq).2.2
    rcases le_total (f p) (f q) with hl|hl <;> nlinarith

def signRoot (p : Point) : ℤ := if 2*p.2≤p.1 then p.2 else p.2-p.1

theorem sign_help {n : ℕ} {B : ℝ} {p : Point} (h : p ∈ grid n B) :
    2*|signRoot p|≤p.1 ∧ (p.1 ∣ signRoot p ^2-(n:ℤ)) := by
  obtain ⟨_,_,hr,hd⟩ := mem_grid.mp h
  unfold signRoot
  split
  · exact ⟨by rw [abs_of_nonneg hr.1];omega,hd⟩
  · refine ⟨by rw [abs_of_nonpos (by omega)];omega,?_⟩
    obtain ⟨w,hw⟩ := hd
    exact ⟨w + p.1 - 2*p.2,by linarith⟩

theorem sign_inj {p q : Point} (hp : 0≤p.2 ∧ p.2<p.1) (hq : 0≤q.2 ∧ q.2<q.1)
    (he : p.1=q.1) (hu : signRoot p=signRoot q) : p=q := by
  apply Prod.ext he
  unfold signRoot at hu
  split_ifs at hu <;> omega

theorem sq4 (x : ℤ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [sq,Int.mul_emod]
  have hl : 0≤x%4 := by omega
  have hh : x%4≤3 := by omega
  interval_cases x%4 <;> decide


theorem boundary {n : ℕ} (hs : Squarefree n) {B : ℝ}
    (S : Finset Point) (hS : ∀ p ∈ S, p ∈ grid n B ∧ p.1^2+signRoot p^2=n) :
    S.card≤n.divisors.card ∧ (n%4=2 ∨ n%4=3 → 2*S.card≤n.divisors.card) := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp
  obtain ⟨r,hr⟩ := hn
  have hc := (hS r hr).2
  let f : Point → ℕ := fun p ↦ Int.gcd n (signRoot p*r.1-signRoot r*p.1)
  have hd : ∀ p ∈ S, f p ∣ n :=
    fun p _ ↦ Int.ofNat_dvd.mp (Int.gcd_dvd_left ..)
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq he
    have h := (hS p hp).1
    have h' := (hS q hq).1
    obtain ⟨h₁,h₂⟩ := det_inj hs (hS p hp).2 (hS q hq).2 hc
      (mem_grid.mp h).1 (mem_grid.mp h').1 (sign_help h).1 (sign_help h').1 he
    exact sign_inj (mem_grid.mp h).2.2.1 (mem_grid.mp h').2.2.1 h₁ h₂
  refine ⟨card_le_card_of_injOn f (fun p hp ↦ Nat.mem_divisors.mpr ⟨hd p hp,hs.ne_zero⟩) hi,?_⟩
  rintro (he|he)
  · have ht : 2 ∣ n := by omega
    have heven : ∀ p ∈ S, 2 ∣ f p := by
      intro p hp
      have hu := det_factor ht (hS p hp).2 hc
      have h2 : Prime ((2:ℕ):ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      apply Int.ofNat_dvd.mp
      apply Int.dvd_coe_gcd (Int.ofNat_dvd.mpr ht)
      rcases h2.dvd_or_dvd hu with h|h
      · exact h
      · omega
    apply dual hs.ne_zero S f hd hi
    intro p hp q hq hh
    apply Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
    rw [← hh]
    exact mul_dvd_mul (heven p hp) (heven q hq)
  · have := sq4 r.1
    have := sq4 (signRoot r)
    omega
end TripleRoot

namespace TripleRoot
open Finset OMA.S_oeis_a393710

abbrev Slot := Triple × Bool × Bool

def decode (s : Slot) : Point :=
  let y : ℤ := if s.2.1 then s.1.2.1 else s.1.2.2
  (y, if s.2.2 then s.1.1 else y - s.1.1)

theorem mint {n : ℕ} {x y z : ℤ} (hx : 0<x) (hy : x<y) (hz : y<z)
    (he : x^2+y*z=n) : (x.toNat,y.toNat,z.toNat) ∈ sol n := by
  refine mem.mpr ⟨by omega,by omega,by omega,?_⟩
  rw [← Nat.cast_inj (R:=ℤ),Nat.cast_add,Nat.cast_pow,Nat.cast_mul,
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega)]
  exact he

theorem interior {n : ℕ} {B : ℝ} (he : B^2=n) {p : Point} (hp : p ∈ grid n B)
    (hr : p.2≠0) (hh : p.1^2+signRoot p^2≠n) :
    ∃ s ∈ sol n ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool), decode s=p := by
  let x := |signRoot p|
  obtain ⟨ha,hb,hs,_⟩ := mem_grid.mp hp
  have hx : 0<x := by
    unfold x signRoot
    split
    · exact abs_pos.mpr hr
    · exact abs_pos.mpr (by omega)
  obtain ⟨ht,hd⟩ := sign_help hp
  change 2*x≤p.1 at ht
  have hxa : x<p.1 := by omega
  have hs' : x^2 = signRoot p^2 := sq_abs _
  obtain ⟨k,hk⟩ := hd
  let z := -k
  have hz : x^2+p.1*z=n := by unfold z; linarith
  have hn : p.1^2≤(n:ℤ) := by
    have := (pow_le_pow_left₀ (by exact_mod_cast ha.le) hb 2).trans he.le
    exact_mod_cast this
  have hz' : x<z := by
    apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith [mul_lt_mul_of_pos_left hxa hx, mul_le_mul_of_nonneg_left ht ha.le]
  have ht' : p.1≠z := by intro hw;rw [← hw] at hz;apply hh;linarith
  have hroot : ∃ b : Bool, (if b then (x.toNat:ℤ) else p.1-x.toNat)=p.2 := by
    rw [Int.toNat_of_nonneg hx.le]
    unfold x signRoot
    split
    · exact ⟨true,by simp [abs_of_nonneg hs.1]⟩
    · exact ⟨false,by simp [abs_of_nonpos (by omega : p.2-p.1≤0)]⟩
  obtain ⟨b,hb⟩ := hroot
  rcases lt_or_gt_of_ne ht' with h|h
  · refine ⟨((x.toNat,p.1.toNat,z.toNat),true,b),?_,?_⟩
    · exact mem_product.mpr ⟨mint hx hxa h hz,by simp⟩
    · simp only [decode, if_true, Int.toNat_of_nonneg ha.le, hb]
  · refine ⟨((x.toNat,z.toNat,p.1.toNat),false,b),?_,?_⟩
    · exact mem_product.mpr ⟨mint hx hz' h (by rw [mul_comm z];exact hz),by simp⟩
    · simp only [decode, Bool.false_eq_true,if_false,Int.toNat_of_nonneg ha.le,hb]

theorem divisor_count {n : ℕ} (hs : Squarefree n) :
    n.divisors.card = 2^n.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero,← Finset.prod_const]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hs hp hd]

theorem root_upper {n : ℕ} (hn : 1<n) (hs : Squarefree n) {B : ℝ} (he : B^2=n) :
    (grid n B).card ≤ 4*a n + 2*2^n.primeFactors.card ∧
    (n%4=2 ∨ n%4=3 → (grid n B).card≤4*a n + 2^n.primeFactors.card) := by
  let G := grid n B
  let Z := fun p : Point ↦ p.2=0
  let T := fun p : Point ↦ p.1^2+signRoot p^2=(n:ℤ)
  let E := G.filter (fun p ↦ ¬Z p)
  have h₀ := zero_half hn hs he (G.filter Z) (fun _ h ↦ mem_filter.mp h)
  have h₁ := boundary (B:=B) hs (E.filter T) (by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).1,h'⟩)
  have h₂ : (E.filter (fun p ↦ ¬T p)).card ≤ 4*a n := by
    have h : Set.SurjOn decode (↑(sol n ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)))
        (↑(E.filter (fun p ↦ ¬T p))) := by
      intro p hp
      obtain ⟨hp,ht⟩ := mem_filter.mp hp
      obtain ⟨hp,hr⟩ := mem_filter.mp hp
      exact interior he hp hr ht
    simpa [a,sol,mul_comm] using Finset.card_le_card_of_surjOn decode h
  rw [← divisor_count hs]
  have hv : (G.filter Z).card+E.card=G.card :=
    Finset.card_filter_add_card_filter_not Z
  have hw := Finset.card_filter_add_card_filter_not (s:=E) T
  change G.card ≤ _ ∧ (_ → G.card ≤ _)
  constructor
  · omega
  intro ho
  have := h₁.2 ho
  omega
end TripleRoot

namespace TripleRoot
open Finset Real OMA.S_oeis_a393710

abbrev cutoff : ℕ := 10^16
def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43}

theorem product_lb {n : ℕ} (hs : Squarefree n) (hh : 14≤n.primeFactors.card) :
    cutoff * 16^(n.primeFactors.card-14) ≤ n := by
  let S := n.primeFactors
  let T := smallPrimes
  have he : T.card=14 := by decide
  have hf : (∏ p ∈ T, p) = 13082761331670030 := by decide
  have h1 : (∏ p ∈ T \ S, p) ≤ 43^(T \ S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun p hp ↦ ?_)
    have h := (mem_sdiff.mp hp).1
    simp [T,smallPrimes] at h
    omega
  have h2 : 43^(S \ T).card ≤ (∏ p ∈ S \ T, p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun p hp ↦ ?_)
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have ht := (Nat.mem_primeFactors.mp hp).1
    by_contra! hlt
    interval_cases p <;> first | solve | exact hq (by decide) | norm_num at ht
  have hi := prod_inter_mul_prod_sdiff S T (fun p ↦ p)
  have hj := prod_inter_mul_prod_sdiff T S (fun p ↦ p)
  rw [inter_comm T S, hf] at hj
  rw [show (∏ p ∈ S, p)=n from Nat.prod_primeFactors_of_squarefree hs] at hi
  have h3 := card_sdiff_add_card_inter S T
  have h4 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at h4
  change 14≤S.card at hh
  have h5 : (S \ T).card = S.card-14+(T \ S).card := by omega
  change cutoff*16^(S.card-14) ≤ n
  apply le_of_mul_le_mul_right _ (by positivity : 0<43^(T \ S).card)
  calc
    _ ≤ 13082761331670030*43^(S.card-14)*43^(T \ S).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = 13082761331670030*43^(S \ T).card := by rw [h5,pow_add,mul_assoc]
    _ ≤ 13082761331670030*(∏ p ∈ S \ T, p) := Nat.mul_le_mul_left _ h2
    _ = n*(∏ p ∈ T \ S, p) := by rw [← hj,← hi];ring
    _ ≤ _ := Nat.mul_le_mul_left n h1

theorem power_scale {n : ℕ} (hn : cutoff≤n) :
    ∃ u : ℝ, 1≤u ∧ (n:ℝ)=(cutoff:ℝ)*u^16 := by
  have ht : 0 < (cutoff:ℝ) := by norm_num [cutoff]
  let x := (n:ℝ)/cutoff
  have hx : 1≤x := by apply (le_div_iff₀ ht).mpr; rw [one_mul];exact_mod_cast hn
  refine ⟨x^((1:ℝ)/16),one_le_rpow hx (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast (by linarith : 0≤x),show ((1:ℝ)/16)*(↑(16:ℕ):ℝ) = 1 by norm_num,
     Real.rpow_one]
  unfold x
  field_simp

theorem factor_bound {n : ℕ} (hs : Squarefree n) {u : ℝ} (hu : 1≤u)
    (he : (n:ℝ)=(cutoff:ℝ)*u^16) :
    (2:ℝ)^n.primeFactors.card ≤ 16384*u^4 := by
  have ht : 0 < (cutoff:ℝ) := by norm_num [cutoff]
  rcases le_total n.primeFactors.card 14 with h|h
  · have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
    have hh := one_le_pow₀ (n:=4) hu
    linarith
  let k := n.primeFactors.card-14
  have hp : (cutoff:ℝ)*16^k ≤ n := by exact_mod_cast product_lb hs h
  rw [he] at hp
  have hk : (2:ℝ)^k ≤ u^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) (by positivity)
    rw [← pow_mul, ← pow_mul, mul_comm k, pow_mul (2:ℝ)]
    simpa only [show (2:ℝ)^4=16 by norm_num,show (4:ℕ)*4=16 by decide] using le_of_mul_le_mul_left hp ht
  rw [show n.primeFactors.card = 14+k by unfold k;omega,pow_add]
  norm_num
  linarith

theorem start_exp : 38<log (4*(cutoff:ℝ)) ∧ log (4*(cutoff:ℝ))<39 := by
  have hh : 0 < 4*(cutoff:ℝ) := by norm_num [cutoff]
  rw [Real.lt_log_iff_exp_lt hh, Real.log_lt_iff_lt_exp hh]
  constructor
  · rw [show (38:ℝ)=↑(38:ℕ)*1 by norm_num,exp_nat_mul]
    apply lt_trans (pow_lt_pow_left₀
      (show Real.exp 1 < 2.72 by linarith [Real.exp_one_lt_d9])
      (Real.exp_pos _).le (by decide : 38≠0))
    norm_num [cutoff]
  · rw [show (39:ℝ)=↑(39:ℕ)*1 by norm_num,exp_nat_mul]
    apply lt_trans _ (pow_lt_pow_left₀
      (show 2.7 < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (by norm_num) (by decide : 39≠0))
    norm_num [cutoff]

theorem logbounds {n : ℕ} (hn : cutoff≤n) {u : ℝ} (hu : 1≤u)
    (he : (n:ℝ)=(cutoff:ℝ)*u^16) : 38<log (4*(n:ℝ)) ∧ log (4*(n:ℝ)) ≤ 39*u := by
  have hh : 0 < 4*(cutoff:ℝ) := by norm_num [cutoff]
  constructor
  · exact start_exp.1.trans_le (Real.log_le_log hh (by exact_mod_cast Nat.mul_le_mul_left 4 hn))
  rw [he,← mul_assoc,Real.log_mul hh.ne' (by positivity),log_pow]
  have hh' := start_exp.2;push_cast at hh' ⊢
  linarith [hh',Real.log_le_sub_one_of_pos (by linarith : 0<u)]

noncomputable def height (n : ℕ) := (grid n (√(n:ℝ))).card

def Lower : Prop := ∀ n : ℕ, cutoff≤n → Squarefree n →
    √(n:ℝ) < (height n:ℝ)*(4*(log (4*(n:ℝ)))^2)

theorem height_lower (hl : Lower) {n : ℕ} (hn : cutoff≤n) (hs : Squarefree n)
    {u : ℝ} (hu : 1≤u) (he : (n:ℝ)=(cutoff:ℝ)*u^16) :
    16400*u^6 < (height n:ℝ) := by
  obtain ⟨ha,hb⟩ := logbounds hn hu he
  have ht : √(n:ℝ)=10^8*u^8 := by
    apply Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity) |>.mpr
    rw [he]
    norm_num [cutoff]
    ring
  have hh := hl n hn hs
  rw [ht] at hh
  have hp := hh.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) hb 2) (by norm_num : (0:ℝ)≤4)) (by positivity))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0≤(6084:ℝ)*u^2)
  linarith [pow_nonneg (by linarith : 0≤u) 8]

theorem sharp_squarefree (hl : Lower) {n : ℕ} (hn : cutoff≤n) (hs : Squarefree n)
    (ho : n%4=2 ∨ n%4=3) : 2≤a n := by
  have hn' : 1<n := by exact lt_of_lt_of_le (by decide : 1<cutoff) hn
  obtain ⟨u,hu,he⟩ := power_scale hn
  have h₁ := height_lower hl hn hs hu he
  have h₂ := factor_bound hs hu he
  have h₃ : (height n:ℝ) ≤ 4*(a n:ℝ)+2^n.primeFactors.card := by
    unfold height
    exact_mod_cast (root_upper hn' hs (Real.sq_sqrt (Nat.cast_nonneg n))).2 ho
  by_contra! he'
  have hz : (a n:ℝ) ≤ 1 := by exact_mod_cast (show a n≤1 by omega)
  linarith [pow_le_pow_right₀ hu (by decide : 4≤6),one_le_pow₀ (n:=4) hu]

theorem all_growth (hl : Lower) : ∀ T : ℕ, {n : ℕ | a n=T}.Finite := by
  apply growth
  intro T
  refine ⟨cutoff*(T+2)^16,?_⟩
  intro n hbig hs
  have hn : cutoff≤n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hbig.le
  have hn' : 1<n := by exact lt_of_lt_of_le (by decide : 1<cutoff) hn
  obtain ⟨u,hu,he⟩ := power_scale hn
  have h₁ := height_lower hl hn hs hu he
  have h₂ := factor_bound hs hu he
  have h₃ : (height n:ℝ) ≤ 4*(a n:ℝ)+2*2^n.primeFactors.card := by
    unfold height
    exact_mod_cast (root_upper hn' hs (Real.sq_sqrt (Nat.cast_nonneg n))).1
  have hm : (T:ℝ)+2 < u := by
    apply lt_of_pow_lt_pow_left₀ 16 (by positivity)
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(cutoff:ℝ))
    rw [← he]
    exact_mod_cast hbig
  have hm' : (2:ℝ)≤u := by linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hh : 4*u^4≤u^6 := by
    rw [show (6:ℕ)=2+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hu' := pow_le_pow_right₀ hu (by decide : 1≤4)
  by_contra! ht
  have h4 : (a n:ℝ)≤T := by exact_mod_cast ht
  linarith
end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

def candidate (n : ℕ) : Prop :=
  ∃ s d : ℕ, 0<s ∧ s≤100000001 ∧ d%2=1 ∧ d ∣ s ∧
    (n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2)

def Prefix : Prop := a 1482=1 ∧ a 1722=0 ∧
  ∀ n : ℕ, 1482<n → n≤200000 → n≠1722 → 2≤a n

def Window : Prop := ∀ n : ℕ, 200000<n → n≤cutoff → (n%4=2 ∨ n%4=3) →
  candidate n → ∃ p r : ℕ, p≤311 ∧ p%2=1 ∧ ¬p ∣ r ∧ r^2 ≡ n [MOD p]

theorem easy {n : ℕ} (hn : 1482<n) (ho : n%4=0 ∨ n%4=1) : 2≤a n := by
  rcases ho with h|h
  · rcases (show n%8=0 ∨ n%8=4 by omega) with hh|hh
    · obtain ⟨z,hz⟩ := block (n:=n) (by decide : 0<2) (by decide : 2<4)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      obtain ⟨w,hw⟩ := block (n:=n) (by decide : 0<4) (by decide : 4<8)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      exact pair hz hw (Or.inl (by decide))
    · obtain ⟨z,hz⟩ := block (n:=n) (by decide : 0<2) (by decide : 2<8)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      obtain ⟨w,hw⟩ := block (n:=n) (by decide : 0<6) (by decide : 6<8)
        (by unfold Nat.ModEq;norm_num;omega) (by omega)
      exact pair hz hw (Or.inl (by decide))
  · obtain ⟨z,hz⟩ := block (n:=n) (by decide : 0<1) (by decide : 1<4)
      (by unfold Nat.ModEq;norm_num;omega) (by omega)
    obtain ⟨w,hw⟩ := block (n:=n) (by decide : 0<3) (by decide : 3<4)
      (by unfold Nat.ModEq;norm_num;omega) (by omega)
    exact pair hz hw (Or.inl (by decide))

theorem sqmod (x : ℕ) : x^2%4=x%2 := by
  rw [Nat.pow_mod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

theorem sqgap {n s d : ℕ} (h : n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2) :
    s^2 ≡ n [MOD d] := by
  have ht : 2*d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hu : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  rcases h with h|h|h|h
  · rw [h]
    simp
  · rw [← h]
    simp
  · rw [h]
    simp
  · rw [← h]
    simp

theorem last_even {n m s t u v : ℕ} (hm : 9 ≤ m) (hn : m^2≤n)
    (hs₀ : 0<s) (ht₀ : 0<t) (hs : s≤100000001) (ht : t≤100000001)
    (hu : u%2=1) (hv : v%2=1) (he : u+2*v=2*m+1)
    (ha : n=s^2+u ∨ n+u=s^2) (hb : n=t^2+2*v ∨ n+2*v=t^2) :
    candidate n ∨ 2≤a n := by
  have hl : ∀ d : ℕ, 3*d≤2*m+1 → 2*d^2≤n := by
    intro d h
    nlinarith [Nat.pow_le_pow_left h 2]
  rcases le_total u v with h|h
  · have hd : n=s^2+u ∨ n+u=s^2 ∨ n=s^2+2*u ∨ n+2*u=s^2 := by tauto
    by_cases hx : u ∣ s
    · exact Or.inl ⟨s,u,hs₀,hs,hu,hx,hd⟩
    exact Or.inr (opposite hu hx (sqgap hd) (hl u (by omega)))
  · have hd : n=t^2+v ∨ n+v=t^2 ∨ n=t^2+2*v ∨ n+2*v=t^2 := by tauto
    by_cases hx : v ∣ t
    · exact Or.inl ⟨t,v,ht₀,ht,hv,hx,hd⟩
    exact Or.inr (opposite hv hx (sqgap hd) (hl v (by omega)))

set_option maxHeartbeats 400000 in
theorem last_odd {n s : ℕ} (hn : 200000<n) (ho : n%4=3)
    (hs : 9 ≤ s) (hl : s≤100000001) (ha : n ≤ s^2+s) (hb : s^2 ≤ n+s) :
    candidate n ∨ 2≤a n := by
  have h4 := sqmod s
  have hh : ∃ d : ℕ, d%2=1 ∧ d ≤ s ∧
      ((n=s^2+d ∨ n+d=s^2) ∨ ((n=s^2+2*d ∨ n+2*d=s^2) ∧ 2*d ≤ s)) := by
    rcases le_total (s^2) n with ht|ht
    · by_cases he : s%2=0
      · exact ⟨n-s^2,by omega,by omega,by omega⟩
      exact ⟨(n-s^2)/2,by omega,by omega,by omega⟩
    · by_cases he : s%2=0
      · exact ⟨s^2-n,by omega,by omega,by omega⟩
      exact ⟨(s^2-n)/2,by omega,by omega,by omega⟩
  obtain ⟨d,hd,hd',h⟩ := hh
  have hq : n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2 := by tauto
  by_cases hz : d ∣ s
  · exact Or.inl ⟨s,d,by omega,hl,hd,hz,hq⟩
  right
  have hne : d≠s := by rintro rfl;exact hz dvd_rfl
  have hlt : d < s := by omega
  have hx : 0 < s%d := Nat.pos_of_ne_zero (fun h ↦ hz (Nat.dvd_of_mod_eq_zero h))
  have hy : s%d<d := Nat.mod_lt s (by omega)
  have hb' : s%d ≤ s-d := by
    have h₁ := Nat.mod_add_div s d
    have h₂ : d≤d*(s/d) := Nat.le_mul_of_pos_right _ (Nat.div_pos hd' (by omega))
    omega
  have hw : (s%d)^2+d^2<n := by
    have hle := Nat.pow_le_pow_left hb' 2
    have ht := Nat.sub_add_cancel hd'
    have hpos : 0<d := by omega
    rcases h with h|h
    · have h₁ : 1 ≤ s-d := by omega
      have hq : s^2 ≤ n+d := by omega
      linarith only [hle,hq,hpos,Nat.pow_le_pow_left (le_of_eq ht) 2, Nat.mul_le_mul_left d h₁]
    · have h₁ : 2 ≤ s-d := by omega
      have hq : s^2 ≤ n+2*d := by omega
      linarith only [hle,hq,hpos,Nat.pow_le_pow_left (le_of_eq ht) 2,Nat.mul_le_mul_left d h₁]
  obtain ⟨z,hz'⟩ := block hx hy (((Nat.mod_modEq s d).pow 2).trans (sqgap hq)) hw
  obtain ⟨w,hw'⟩ := block (n:=n) (by decide : 0<1) (by decide : 1<2)
    (by unfold Nat.ModEq;norm_num;omega) (by omega)
  exact pair hz' hw' (Or.inr (by omega))

end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

set_option maxHeartbeats 400000 in
theorem screen {n : ℕ} (hn : 200000<n) (hu : n≤cutoff)
    (ho : n%4=2 ∨ n%4=3) : candidate n ∨ 2≤a n := by
  let m := Nat.sqrt n
  have hm : 9 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have hh : m≤100000000 := by
    have hh' : 100000000^2=cutoff := by decide
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp ((Nat.sqrt_le' n).trans (hu.trans hh'.ge))
  have h₁ : m^2≤n := Nat.sqrt_le' n
  have h₂ : n<(m+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have h₃ : (m+1)^2=m^2+2*m+1 := by ring
  have hs := sqmod m
  have hs' := sqmod (m+1)
  rcases ho with he|he
  · rcases (show m%2=0 ∨ m%2=1 by omega) with h|h
    · exact last_even (s:=m+1) (t:=m) (u:=(m+1)^2-n) (v:=(n-m^2)/2)
        hm h₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact last_even (s:=m) (t:=m+1) (u:=n-m^2) (v:=((m+1)^2-n)/2)
        hm h₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rcases le_or_gt n (m^2+m) with h|h
    · exact last_odd hn he hm (by omega) h (by omega)
    · exact last_odd (s:=m+1) hn he (by omega) (by omega) (by omega) (by omega)

theorem through (h₁ : Prefix) (h₂ : Window) {n : ℕ} (hn : 1482<n)
    (hu : n≤cutoff) (hne : n≠1722) : 2≤a n := by
  rcases le_or_gt n 200000 with h|h
  · exact h₁.2.2 n hn h hne
  by_cases ho : n%4=0 ∨ n%4=1
  · exact easy hn ho
  have h' : n%4=2 ∨ n%4=3 := by omega
  rcases screen h hu h' with hs|ht
  · obtain ⟨p,r,hp,hp',hr,hr'⟩ := h₂ n h hu h' hs
    exact opposite hp' hr hr' (by nlinarith [Nat.pow_le_pow_left hp 2])
  exact ht

theorem tiny_kernel {n d b : ℕ} (hn : cutoff≤n) (hd : 0<d) (hd' : d≤1722)
    (he : n=d*b^2) : 2≤a n := by
  let q := step d 0
  obtain ⟨h₁,h₂,hr,hu⟩ := step_spec hd 0
  have hq : q≤6887 := by unfold q step;norm_num;omega
  have hl : 2*q^4<n :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq 4)).trans_lt
      ((show 2*6887^4<cutoff by decide).trans_le hn)
  obtain ⟨⟨x,y,z⟩,hs,hy⟩ := witness (show 2≤q from le_trans (by decide) h₁) he hl hr hu
  obtain ⟨hx,hyx,_,heq⟩ := mem.mp hs
  have hm : x^2 ≡ n [MOD y] := by rw [← heq];simp
  have hnz : ¬ y ∣ x := fun h ↦ (not_le_of_gt hyx) (Nat.le_of_dvd hx h)
  change y=q ∨ y=q^2 at hy
  change q%4=3 at h₂
  rcases hy with rfl|rfl
  · exact opposite (by omega) hnz hm
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by decide : 2≤4))).trans hl.le)
  · have ho : q^2%4=1 := by rw [Nat.pow_mod,h₂]
    exact opposite (by omega) hnz hm (by rw [← pow_mul];exact hl.le)

theorem tail (hl : Lower) (h₁ : Prefix) (h₂ : Window) {n : ℕ}
    (hn : 1482<n) (hne : n≠1722) : 2≤a n := by
  rcases le_or_gt n cutoff with hu|hu
  · exact through h₁ h₂ hn hu hne
  obtain ⟨d,b,hs,hd,hb,he⟩ := split_off n (by omega)
  rcases le_or_gt d 1722 with ht|ht
  · exact tiny_kernel hu.le hd ht he
  rw [he]
  apply le_trans _ (scale hb)
  rcases le_or_gt d cutoff with h|h
  · exact through h₁ h₂ (by omega) h (by omega)
  by_cases ho : d%4=0 ∨ d%4=1
  · exact easy ((show 1482<cutoff by decide).trans h) ho
  exact sharp_squarefree hl h.le hs (by omega)

theorem conditional (hl : Lower) (h₁ : Prefix) (h₂ : Window) :
    type_of% @OMA.S_oeis_a393710.main := by
  refine ⟨all_growth hl,⟨h₁.2.1,?_⟩,h₁.1,?_⟩
  · intro n hn
    have := tail hl h₁ h₂ (show 1482<n by omega) (by omega)
    omega
  · intro n hn
    by_cases h : n=1722
    · rw [h,h₁.2.1]
      decide
    have := tail hl h₁ h₂ hn h
    omega
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def fmajor (V η y : ℝ) :=
  (y-V+1/(1+η))*exp (-(1+η)*y)

noncomputable def gmajor (V η y : ℝ) :=
  (1+η)*((y-V)/η+1/η^2)*exp (-η*y)

theorem dfmajor {η : ℝ} (he : 0<η) (V y : ℝ) :
    HasDerivAt (fmajor V η) (-(1+η)*(y-V)*exp (-(1+η)*y)) y := by
  unfold fmajor
  convert! (((hasDerivAt_id' y).sub_const V).add_const (1/(1+η))).mul
    (((hasDerivAt_id' y).const_mul (-(1+η))).exp) using 1
  field_simp
  ring

theorem dgmajor {η : ℝ} (he : 0<η) (V y : ℝ) :
    HasDerivAt (gmajor V η) (-(1+η)*(y-V)*exp (-η*y)) y := by
  unfold gmajor
  convert! (((((hasDerivAt_id' y).sub_const V).div_const η).add_const (1/η^2)).const_mul
    (1+η)).mul (((hasDerivAt_id' y).const_mul (-η)).exp) using 1
  field_simp
  ring

theorem monotone_tail {M C V η x y : ℝ} (he : 0<η) (hc : 0≤C)
    (hx : V≤x) (hy : x≤y) (hm : M≤C*exp x) :
    M*fmajor V η x-C*gmajor V η x ≤ M*fmajor V η y-C*gmajor V η y := by
  let f := fun z ↦ M*fmajor V η z-C*gmajor V η z
  let f' := fun z ↦ (1+η)*(z-V)*exp (-(1+η)*z)*(C*exp z-M)
  have hd : ∀ z, HasDerivAt f (f' z) z := by
    intro z
    unfold f f'
    convert! ((dfmajor he V z).const_mul M).sub ((dgmajor he V z).const_mul C) using 1
    rw [show -η*z= -(1+η)*z+z by ring, exp_add]
    ring
  have hu : MonotoneOn f (Set.Ici x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=f') (convex_Ici _)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).hasDerivWithinAt)
    intro z hz
    have hz' : x≤z := interior_subset hz
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (by linarith) (sub_nonneg.mpr (hx.trans hz'))) (exp_pos _).le)
      (sub_nonneg.mpr (hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz') hc)))
  exact hu (Set.self_mem_Ici) hy hy

theorem term_bound {C M V η y : ℝ} (he : 0<η) (hc : 0≤C)
    (hy : V≤y) (hm : M≤C*exp y) :
    M*fmajor V η y≤C*gmajor V η y := by
  have hv := sub_nonneg.mpr hy
  apply (mul_le_mul_of_nonneg_right hm (by unfold fmajor;positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  unfold fmajor gmajor
  rw [mul_left_comm,← exp_add,show y+ -(1+η)*y= -η*y by ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  field_simp
  nlinarith

theorem tail_finite {α : Type} [DecidableEq α] {C V η : ℝ} (he : 0<η) (hc : 0≤C)
    (w f : α → ℝ) (S : Finset α)
    (hw : ∀ i ∈ S, 0≤w i) (hf : ∀ i ∈ S, V≤f i)
    (hm : ∀ T ⊆ S, ∀ y : ℝ, V≤y → (∀ i ∈ T, f i ≤ y) → ∑ i ∈ T, w i ≤ C*exp y) :
    ∑ i ∈ S, w i * ((f i-V)*exp (-(1+η)*f i)) ≤ C*gmajor V η V := by
  have hh : ∀ T ⊆ S, ∀ y : ℝ, V≤y → (∀ i ∈ T, f i≤y) →
      ∑ i ∈ T, w i*fmajor V η (f i) ≤
      (∑ i ∈ T,w i)*fmajor V η y + C*(gmajor V η V-gmajor V η y) := by
    intro T
    induction T using Finset.induction_on_max_value f with
    | empty =>
      intro _ y hv _
      have h := monotone_tail (M:=0) he hc le_rfl hv (by positivity)
      simp only [sum_empty]
      linarith
    | insert a T ha hmax ih =>
      intro ht y _ hy
      have h₁ := hf a (ht (mem_insert_self _ _))
      have h₂ := ih ((subset_insert _ _).trans ht) (f a) h₁ hmax
      have h₃ : ∀ j ∈ insert a T, f j ≤ f a := by
        intro j hj
        rcases mem_insert.mp hj with rfl|hh
        · exact le_rfl
        exact hmax j hh
      have h₄ := monotone_tail he hc h₁ (hy a (mem_insert_self _ _))
        (hm _ ht (f a) h₁ h₃)
      rw [sum_insert ha] at h₄
      rw [sum_insert ha,sum_insert ha]
      linarith
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp only [sum_empty]
    unfold gmajor
    rw [sub_self]
    positivity
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image f hn
  have h₁ := hh S (by rfl) (f a) (hf a ha) hmax
  have h₂ := term_bound he hc (hf a ha) (hm S (by rfl) (f a) (hf a ha) hmax)
  apply le_trans _ (show ∑ i ∈ S, w i*fmajor V η (f i) ≤ C*gmajor V η V by linarith)
  refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (exp_pos _).le
end TripleRoot

namespace TripleRoot
open Finset Real

def mods (n m : ℕ) : Finset ℕ := (range m).filter fun x ↦ x^2 ≡ n [MOD m]
def R (n m : ℕ) := (mods n m).card

theorem in_mods {n m x : ℕ} :
    x ∈ mods n m ↔ x < m ∧ x^2 ≡ n [MOD m] := by simp [mods]

theorem two_roots (n : ℕ) : R n 2 = 1 := by
  have hh : mods n 2 = {n%2} := by
    ext x
    rw [in_mods,mem_singleton]
    by_cases hx : x<2
    · interval_cases x <;> unfold Nat.ModEq <;> norm_num
    · omega
  rw [R,hh,card_singleton]

theorem lift_roots (n a b : ℕ) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    R n a * R n b ≤ R n (a*b) := by
  let f : ℕ × ℕ → ℕ := fun p ↦ (Nat.chineseRemainder hc p.1 p.2).val
  unfold R
  rw [← card_product]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    refine in_mods.mpr ⟨Nat.chineseRemainder_lt_mul hc x y ha.ne' hb.ne',?_⟩
    have h₁ := ((Nat.chineseRemainder hc x y).property.1.pow 2).trans (in_mods.mp hx).2
    have h₂ := ((Nat.chineseRemainder hc x y).property.2.pow 2).trans (in_mods.mp hy).2
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp h'
    have hs := (Nat.chineseRemainder hc x y).property
    have ht := (Nat.chineseRemainder hc u v).property
    change (Nat.chineseRemainder hc x y).val=(Nat.chineseRemainder hc u v).val at he
    rw [he] at hs
    have h₁ := hs.1.symm.trans ht.1
    have h₂ := hs.2.symm.trans ht.2
    unfold Nat.ModEq at h₁ h₂
    rw [Nat.mod_eq_of_lt (in_mods.mp hx).1,Nat.mod_eq_of_lt (in_mods.mp hu).1] at h₁
    rw [Nat.mod_eq_of_lt (in_mods.mp hy).1,Nat.mod_eq_of_lt (in_mods.mp hv).1] at h₂
    exact Prod.ext h₁ h₂

def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def mass (n : ℕ) (s : Finset ℕ) : ℕ := ∏ p ∈ s, R n p

theorem mod_pos {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) : 0 < modulus s :=
  prod_pos fun p hp ↦ (h p hp).pos

theorem mass_le (n : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
    mass n s ≤ R n (modulus s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [mass,prod_empty,modulus,prod_empty]
    exact Finset.card_pos.mpr ⟨0,in_mods.mpr ⟨by decide,by unfold Nat.ModEq;omega⟩⟩
  | @insert a s ha ih =>
    have hp := h a (mem_insert_self _ _)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ h p (mem_insert_of_mem hp)
    have hc : Nat.Coprime a (modulus s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hv
      exact (Nat.coprime_primes hp (hs p hv)).mpr (by rintro rfl;contradiction)
    rw [show modulus (insert a s)=a*modulus s from prod_insert ha,
      show mass n (insert a s)=R n a*mass n s from prod_insert ha]
    exact (Nat.mul_le_mul_left _ (ih hs)).trans (lift_roots n _ _ hp.pos (mod_pos hs) hc)

theorem mod_log {s : Finset ℕ} (h : ∀ p ∈ s, Nat.Prime p) :
    log (modulus s) = ∑ p ∈ s, Real.log p := by
  unfold modulus
  rw [Nat.cast_prod,Real.log_prod (fun p hp ↦ by exact_mod_cast (h p hp).ne_zero)]

theorem root_mass {n : ℕ} {S : Finset (Finset ℕ)}
    (hh : ∀ s ∈ S, ∀ p ∈ s, Nat.Prime p)
    {y : ℝ} (hy : ∀ s ∈ S, log (modulus s) ≤ y) :
    (∑ s ∈ S, (mass n s:ℝ)) ≤ (grid n (exp y)).card := by
  have hl : (∑ s ∈ S, mass n s) ≤ (S.sigma fun s ↦ mods n (modulus s)).card := by
    rw [card_sigma]
    exact sum_le_sum fun s hs ↦ mass_le n s (hh s hs)
  let f : (Σ _ : Finset ℕ, ℕ) → Point := fun z ↦ (modulus z.1,z.2)
  suffices hu : (S.sigma fun s ↦ mods n (modulus s)).card ≤ (grid n (exp y)).card by
    exact_mod_cast hl.trans hu
  apply card_le_card_of_injOn f
  · rintro ⟨s,r⟩ h
    obtain ⟨hs,hr⟩ := mem_sigma.mp h
    have hp := mod_pos (hh s hs)
    obtain ⟨hr,he⟩ := in_mods.mp hr
    have hb := Real.exp_le_exp.mpr (hy s hs)
    rw [Real.exp_log (by exact_mod_cast hp)] at hb
    refine mem_grid.mpr ⟨by exact_mod_cast hp,by simpa using hb,⟨by omega,by omega⟩,?_⟩
    simpa using Nat.modEq_iff_dvd.mp he.symm
  · rintro ⟨s,r⟩ h ⟨t,v⟩ h' he
    obtain ⟨hs,hr⟩ := mem_sigma.mp h
    obtain ⟨ht,hv⟩ := mem_sigma.mp h'
    simp only [f,Prod.mk.injEq,Nat.cast_inj] at he
    have hc := Nat.primeFactors_prod (hh s hs)
    change (modulus s).primeFactors=s at hc
    rw [he.1,modulus,Nat.primeFactors_prod (hh t ht)] at hc
    rw [hc,he.2]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem product_log (w f : ℕ → ℝ) (hw : ∀ i, 0≤w i) (E : Finset ℕ) :
    (∑ s ∈ E.powerset, (∏ p ∈ s, w p)*(∑ p ∈ s, f p)) =
    (∏ p ∈ E, (1+w p)) * (∑ p ∈ E, (w p*f p)/(1+w p)) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [sum_powerset_insert ha,prod_insert ha,sum_insert ha]
    have ht : (∑ s ∈ E.powerset, (∏ p ∈ insert a s,w p)*(∑ p ∈ insert a s,f p)) =
        w a*f a * (∑ s ∈ E.powerset, ∏ p ∈ s,w p) +
        w a * (∑ s ∈ E.powerset, (∏ p ∈ s, w p)*(∑ p ∈ s, f p)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      have h : a ∉ s := fun h ↦ ha (mem_powerset.mp hs h)
      rw [sum_insert h,prod_insert h]
      ring
    rw [ht,ih,← prod_one_add]
    have hp : 0<1+w a := by linarith [hw a]
    field_simp
    ring

noncomputable def wp (n : ℕ) (η : ℝ) (p : ℕ) :=
  (R n p:ℝ)*exp (-(1+η)*log p)

noncomputable def wt (n : ℕ) (V η : ℝ) (s : Finset ℕ) :=
  (mass n s:ℝ)*((log (modulus s)-V)*exp (-(1+η)*log (modulus s)))

theorem expansion {n : ℕ} {η V : ℝ} (E : Finset ℕ) (hh : ∀ p ∈ E, Nat.Prime p)
    (hs : V < ∑ p ∈ E, (wp n η p*log p)/(1+wp n η p)) :
    0 < ∑ s ∈ E.powerset, wt n V η s := by
  let w := wp n η
  have hw : ∀ p, 0≤w p := by intro p;unfold w wp;positivity
  have ht : ∀ s ∈ E.powerset, wt n V η s =
      ((∏ p ∈ s,w p)*(∑ p ∈ s,log p)) - V*(∏ p ∈ s,w p) := by
    intro s h
    have h' : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ hh p (mem_powerset.mp h hp)
    unfold wt w wp mass
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, mod_log h',Nat.cast_prod]
    ring
  rw [sum_congr rfl ht,sum_sub_distrib,← mul_sum,
    product_log w (fun p ↦ log p) hw,← prod_one_add,mul_comm V,← mul_sub]
  exact mul_pos (prod_pos (fun p _ ↦ by linarith [hw p])) (sub_pos.mpr hs)

theorem positive_sum {n : ℕ} {η V : ℝ} (E : Finset ℕ) (he : 2 ∈ E)
    (hv : 1≤V) (hh : 0 < ∑ s ∈ E.powerset, wt n V η s) :
    V+(V-log 2)*exp (-(1+η)*log 2) <
    ∑ s ∈ E.powerset with V≤log (modulus s), wt n V η s := by
  let T := E.powerset.filter (fun s ↦ ¬V≤log (modulus s))
  have hlog : log 2<1 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr
    linarith [Real.exp_one_gt_d9]
  have hsub : ({∅,{2}} : Finset (Finset ℕ)) ⊆ T := by
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · simp [T,modulus];linarith
    rw [mem_singleton.mp hs]
    simp [T,modulus,he]
    linarith
  have hst : (∑ s ∈ T, wt n V η s) ≤ ∑ s ∈ ({∅,{2}}:Finset (Finset ℕ)),wt n V η s := by
    rw [← neg_le_neg_iff,← sum_neg_distrib,← sum_neg_distrib]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro s hs _
    apply neg_nonneg.mpr
    unfold wt
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hs).2))
        (exp_pos _).le)
  rw [sum_insert (by simp),sum_singleton] at hst
  have h₀ : wt n V η ∅ = -V := by simp [wt,modulus,mass]
  have h₂ : wt n V η {2}=(log 2-V)*exp (-(1+η)*log 2) := by
    simp [wt,modulus,mass,two_roots]
  rw [h₀,h₂] at hst
  rw [← sum_filter_add_sum_filter_not _ (fun s ↦ V≤log (modulus s))] at hh
  unfold T at hst
  linarith
end TripleRoot

namespace TripleRoot
open Finset Real

def PrimeInput : Prop := ∀ n : ℕ, cutoff≤n → Squarefree n →
  let t := log (4*(n:ℝ))
  let η := 1/(4*t)
  ∃ E : Finset ℕ, 2 ∈ E ∧ (∀ p ∈ E, Nat.Prime p) ∧
    9*t/4 < ∑ p ∈ E, (wp n η p * log p)/(1+wp n η p)

theorem no_square {n : ℕ} (hn : 1<n) (hs : Squarefree n) (u k : ℤ) (hk : 0<k) :
    u^2 ≠ (n:ℤ)*k^2 := by
  intro he
  have he' : (u:ℚ)^2=(n:ℚ)*(k:ℚ)^2 := by exact_mod_cast he
  have hk' : 0<(k:ℚ) := by exact_mod_cast hk
  have hh : IsSquare (n:ℚ) := by
    refine ⟨(u:ℚ)/k,?_⟩
    rw [←sq,div_pow,he']
    field_simp
  obtain ⟨m,hm⟩ := Rat.isSquare_natCast_iff.mp hh
  rw [← sq] at hm
  have hne : m≠1 := by intro hx;rw [hx] at hm;norm_num at hm;omega
  rw [hm] at hs
  exact absurd ((Nat.squarefree_pow_iff hne (by decide : 2≠0)).mp hs).2 (by decide)

theorem log_root {n : ℕ} (hn : cutoff≤n) :
    38<log (4*(n:ℝ)) ∧ 9+(3:ℝ)/2*log (√(n:ℝ)) ≤ log (4*(n:ℝ)) := by
  obtain ⟨u,hu,he⟩ := power_scale hn
  have ht := (logbounds hn hu he).1
  have hp : 0<n := lt_of_lt_of_le (by decide : 0<cutoff) hn
  have hh : log (n:ℝ) ≤ log (4*(n:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [Real.log_sqrt (by positivity)]
  exact ⟨ht,by linarith⟩

theorem numerical {t C : ℝ} (ht : 38<t) (hc : 0≤C)
    (h : let V := 9*t/4; let η := 1/(4*t)
      V+(V-log 2)*exp (-(1+η)*log 2)< C*gmajor V η V) :
    1<4*t*C := by
  let V := 9*t/4
  let η := 1/(4*t)
  have ht' : 0<t := by linarith
  have hη : 0<η := by unfold η; positivity
  have hη' : 1+η≤101/100 := by
    have hh : η≤1/100 := by unfold η;rw [div_le_iff₀ (by positivity)];linarith
    linarith
  have he : 0<log 2 := log_pos (by norm_num)
  have h₂ : log 2<1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hv : 1<V := by unfold V;linarith
  have hw : 1/4 ≤ exp (-(1+η)*log 2) := by
    have hh : exp (-(2:ℝ)*log 2)=1/4 := by
      rw [neg_mul,exp_neg,two_mul,exp_add,exp_log (by norm_num)]
      norm_num
    rw [← hh]
    exact exp_le_exp.mpr (by nlinarith)
  have hu : 8*t/3 < V+(V-log 2)*exp (-(1+η)*log 2) := by
    have := mul_le_mul_of_nonneg_left hw (show 0≤V-log 2 by linarith)
    unfold V at *
    linarith
  by_contra! hsmall
  have hx : exp (-η*V) ≤ 16/25 := by
    have hz : η*V=9/16 := by unfold η V;field_simp;ring
    rw [neg_mul,hz,exp_neg]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    linarith [Real.add_one_le_exp (9/16)]
  have hf : C*gmajor V η V ≤ 8*t/3 := by
    have h1 : C*(1+η)*exp (-η*V) ≤ C*(101/100)*(16/25) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hη' hc) hx (exp_pos _).le (by positivity)
    have hu' := mul_le_mul_of_nonneg_right h1 (show 0≤(4*t)^2 by positivity)
    have hz : C*gmajor V η V = C*(1+η)*exp (-η*V)*(4*t)^2 := by
      unfold gmajor η
      rw [sub_self,zero_div,zero_add]
      field_simp
    rw [hz]
    apply hu'.trans
    linarith [mul_le_mul_of_nonneg_right hsmall ht'.le]
  exact (not_lt_of_ge hf) (hu.trans h)

theorem lower_of_prime (h : PrimeInput) : Lower := by
  intro n hn hs
  let B := √(n:ℝ)
  let t := log (4*(n:ℝ))
  let V := 9*t/4
  let η := 1/(4*t)
  have hn' : 1<n := lt_of_lt_of_le (by decide : 1<cutoff) hn
  have hb : 0<B := by unfold B;positivity
  have hb' : B^2=((n:ℤ):ℝ) := by simp [B]
  have ht : 38<t := (log_root hn).1
  have ht' : 0<t := by linarith
  have hη : 0<η := by unfold η;positivity
  have hv : 1≤V := by unfold V;linarith
  obtain ⟨E,he,hep,h₁⟩ := h n hn hs
  have h₂ := positive_sum E he hv (expansion (η:=η) (V:=V) E hep h₁)
  let S := E.powerset.filter (fun s ↦ V≤log (modulus s))
  let C := (height n:ℝ)*t/B
  have hc : 0≤C := by unfold C;positivity
  have h₃ : ∀ T ⊆ S, ∀ y : ℝ, V≤y → (∀ i ∈ T, log (modulus i)≤y) →
      ∑ i ∈ T, (mass n i:ℝ) ≤ C*exp y := by
    intro T hT y hy hx
    have hl : ∀ s ∈ T, ∀ p ∈ s, Nat.Prime p := by
      intro s hs p hp
      exact hep p (mem_powerset.mp (mem_filter.mp (hT hs)).1 hp)
    have hg : B ≤ exp y := by
      apply (Real.log_le_iff_le_exp hb).mp
      have := (log_root hn).2
      change 9+(3:ℝ)/2*log B ≤ t at this
      unfold V at hy
      linarith
    apply (root_mass (n:=n) hl hx).trans
    apply (root_mean hb hb' (no_square hn' hs) hg (log_root hn).2).trans
    unfold C t height B
    exact le_of_eq (by ring)
  have h₄ := tail_finite hη hc (fun i ↦ (mass n i:ℝ)) (fun i ↦ log (modulus i)) S
    (by intros;positivity) (fun i hi ↦ (mem_filter.mp hi).2) h₃
  have h₅ := numerical (C:=C) ht hc (h₂.trans_le h₄)
  unfold C at h₅
  rw [← mul_div_assoc,lt_div_iff₀ hb,one_mul] at h₅
  change B < (height n:ℝ)*(4*t^2)
  linarith

theorem conditional_prime (h : PrimeInput) (h₁ : Prefix) (h₂ : Window) :
    type_of% @OMA.S_oeis_a393710.main := conditional (lower_of_prime h) h₁ h₂
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def aux (a b η x : ℝ) :=
  (a*x-b+a/η)*exp (-η*x)

theorem below_step {a b η x y M : ℝ} (ha : 0≤a) (he : 0<η) (hxy : x≤y)
    (hM : a*y-b≤M) :
    aux a b η x - aux a b η y ≤ M*(exp (-η*x)-exp (-η*y)) := by
  have h : exp (-η*y) ≤ exp (-η*x) := exp_le_exp.mpr (by nlinarith)
  have hh : exp (-η*x)*(1-η*(y-x)) ≤ exp (-η*y) := by
    rw [show -η*y = -η*x+ -(η*(y-x)) by ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith [add_one_le_exp (-(η*(y-x)))]
  have h₁ := mul_le_mul_of_nonneg_left hh ha
  apply le_trans _ (mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr h))
  unfold aux
  generalize exp (-η*x) = u at *
  generalize exp (-η*y) = v at *
  field_simp
  linarith

theorem below_aux {α : Type} [DecidableEq α] {a b η X : ℝ} (ha : 0<a) (he : 0<η)
    (w f : α → ℝ) (hw : ∀ i, 0≤w i) (E : Finset α)
    {Y : ℝ} (hy : X≤Y) (hY : ∀ p ∈ E, f p≤Y)
    (hp : ∀ y : ℝ, X≤y → y≤Y → a*y-b ≤ ∑ p ∈ E with f p<y, w p) :
    aux a b η X - aux a b η Y + (∑ p ∈ E, w p)*exp (-η*Y) ≤
    ∑ p ∈ E, w p*exp (-η*f p) := by
  induction E using Finset.induction_on_max_value f generalizing Y with
  | empty =>
    have hh := hp Y hy le_rfl
    simp only [filter_empty,sum_empty] at hh
    simp only [sum_empty]
    linarith [below_step ha.le he hy hh]
  | insert i E hi hmax ih =>
    have hY' := hY i (mem_insert_self _ _)
    have h₁ : a*Y-b ≤ ∑ p ∈ insert i E,w p :=
      (hp Y hy le_rfl).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ ↦ hw p))
    rcases le_total X (f i) with h|h
    · have h₂ : ∀ y : ℝ, X≤y → y≤f i → a*y-b ≤ ∑ p ∈ E with f p<y, w p := by
        intro y hxy hyi
        simpa [filter_insert,not_lt.mpr hyi] using hp y hxy (hyi.trans hY')
      have h₃ := below_step ha.le he hY' h₁
      have h₄ := ih h hmax h₂
      rw [sum_insert hi] at h₃
      rw [sum_insert hi,sum_insert hi]
      linarith
    · have h₂ : (∑ p ∈ insert i E,w p)*exp (-η*X) ≤
          ∑ p ∈ insert i E, w p*exp (-η*f p) := by
        rw [sum_mul]
        apply sum_le_sum
        intro p hp
        have hu : f p≤X := by
          rcases mem_insert.mp hp with rfl|hp
          · exact h
          exact (hmax p hp).trans h
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (hw p)
      linarith [below_step ha.le he hy h₁]

theorem below {α : Type} [DecidableEq α] {a b η X Y : ℝ} (ha : 0<a) (he : 0<η)
    (w f : α → ℝ) (hw : ∀ i, 0≤w i) (E : Finset α)
    (hx : a*X=b) (hy : X≤Y) (hY : ∀ p ∈ E, f p≤Y)
    (hp : ∀ y : ℝ, X≤y → y≤Y → a*y-b ≤ ∑ p ∈ E with f p<y, w p) :
    (a/η)*(exp (-η*X)-exp (-η*Y)) ≤ ∑ p ∈ E, w p*exp (-η*f p) := by
  have h₁ : a*Y-b ≤ ∑ p ∈ E, w p :=
    (hp Y hy le_rfl).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ ↦ hw p))
  apply le_trans _ (below_aux ha he w f hw E hy hY hp)
  unfold aux
  rw [hx]
  linarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (-η*Y)).le]

theorem below_numerical {t : ℝ} (ht : 38<t) :
    let η := 1/(4*t)
    9*t/4 < ((63/64)/η)*(exp (-η*(16*t/9))-exp (-η*(32*t))) := by
  have ht' : 0<t := by linarith
  dsimp only
  rw [show -(1/(4*t))*(16*t/9)= -(2:ℝ)/9 + -(2:ℝ)/9 by field_simp;ring,
      show -(1/(4*t))*(32*t)= -(8:ℝ) by field_simp;ring,exp_add,exp_neg (8:ℝ)]
  have he : (256:ℝ)≤exp 8 := by
    rw [show (8:ℝ)=(↑(8:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact (show (256:ℝ)=2^8 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 8)
  have hi : (exp 8)⁻¹≤1/256 := by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) he
  have hh := add_one_le_exp (-(2:ℝ)/9)
  rw [show (63/64)/(1/(4*t))=63/16*t by field_simp;ring]
  have hb : (49:ℝ)/81-1/256 ≤
      exp (-(2:ℝ)/9)*exp (-(2:ℝ)/9)-(exp 8)⁻¹ := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hb ht'.le]
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def ps (X : ℝ) := (Icc 2 ⌊X⌋₊).filter Nat.Prime

theorem in_ps {X : ℝ} (hx : 0≤X) {p : ℕ} :
    p ∈ ps X ↔ p.Prime ∧ (p:ℝ)≤X := by
  simp only [ps,mem_filter,mem_Icc]
  exact ⟨fun h ↦ ⟨h.2,(Nat.cast_le.mpr h.1.2).trans (Nat.floor_le hx)⟩,
    fun h ↦ ⟨⟨h.1.two_le,Nat.le_floor h.2⟩,h.1⟩⟩

theorem two_max (n : ℕ) {p : ℕ} (hp : p.Prime) : R n p ≤ 2 := by
  unfold R
  rcases (mods n p).eq_empty_or_nonempty with he|hh
  · simp [he]
  obtain ⟨x,hx⟩ := hh
  obtain ⟨hx,hxe⟩ := in_mods.mp hx
  have hs : mods n p ⊆ {x,p-x} := by
    intro y hy
    obtain ⟨hy,hye⟩ := in_mods.mp hy
    have hd := Nat.modEq_iff_dvd.mp (hxe.trans hye.symm)
    rw [Nat.cast_pow,Nat.cast_pow,sq_sub_sq,mul_comm] at hd
    have hi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    simp only [mem_insert,mem_singleton]
    rcases hi.dvd_or_dvd hd with h|h
    · have hu := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    · obtain ⟨k,hk⟩ := h
      rcases lt_trichotomy k 1 with ht|rfl|ht
      · have h₁ := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) (by omega : k≤0)
        omega
      · omega
      · have h₁ := mul_le_mul_of_nonneg_left (by omega : 2≤k) (Int.natCast_nonneg p)
        omega
  apply (card_le_card hs).trans
  simpa using (Finset.card_insert_le x ({p-x}:Finset ℕ))

theorem telescoping {x : ℝ} (hx : 1≤x) :
    4*log (x+1)/(x+1)^2 ≤ 8*(1/√x-1/√(x+1)) := by
  have hp : 0<x := by linarith
  have hl := log_le_sub_one_of_pos (show 0<√(x+1)/2 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)] at hl
  have h₂ : log 2<1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [Real.exp_one_gt_d9])
  have hh : log (x+1)≤√(x+1) := by linarith
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4))
    (sq_nonneg (x+1))).trans
  let u := √x
  let v := √(x+1)
  have hu : 0<u := by unfold u;positivity
  have hv : 0<v := by unfold v;positivity
  have ht : u≤v := Real.sqrt_le_sqrt (by linarith)
  have he : v^2=x+1 := Real.sq_sqrt (by positivity)
  have he' : u^2=x := Real.sq_sqrt hp.le
  have hw : 1/u-1/v=1/(u*v*(u+v)) := by
    field_simp
    nlinarith
  change 4*v/(x+1)^2 ≤ 8*(1/u-1/v)
  rw [hw,← he]
  field_simp
  nlinarith

theorem sum_loss (N : ℕ) :
    ∑ p ∈ Icc 2 N, 4*log (p:ℝ)/(p:ℝ)^2 ≤ 8 := by
  by_cases h : N=0
  · simp [h]
  suffices hu : ∑ p ∈ Icc 2 N,4*log (p:ℝ)/(p:ℝ)^2 ≤ 8*(1-1/√(N:ℝ)) by
    exact hu.trans (by linarith [show 0≤1/√(N:ℝ) by positivity])
  induction N with
  | zero => contradiction
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl|hN
    · simp
    have hh := ih hN
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    linarith [telescoping (x:=(N:ℝ)) (by exact_mod_cast (show 1≤N by omega))]

end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def base (n p : ℕ) := (R n p:ℝ)*log p/p

def Profile : Prop := ∀ n : ℕ, cutoff≤n → Squarefree n →
    ∀ x : ℝ, 1≤x →
      (63:ℝ)/64*log x-3/2*log (4*(n:ℝ)) ≤ ∑ p ∈ ps x, base n p

noncomputable def score (n : ℕ) (η : ℝ) (p : ℕ) :=
  base n p/(1+wp n η p)

theorem score_nonneg (n : ℕ) (η : ℝ) (p : ℕ) : 0 ≤ score n η p := by
  by_cases h : p=0
  · simp [score,base,h]
  have hp : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have hh := log_nonneg hp
  unfold score base wp
  positivity

theorem penalty {n p : ℕ} (hp : p.Prime) {η : ℝ} (he : 0<η) :
    base n p ≤ score n η p + 4*log p / (p:ℝ)^2 := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hh : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast (show 1≤p from hp.pos))
  have h2 : (R n p:ℝ)≤2 := by exact_mod_cast two_max n hp
  have hn : 0 ≤ (R n p:ℝ) := by positivity
  have hw : wp n η p≤2/(p:ℝ) := by
    have hq : exp (-(1+η)*log p) ≤ exp (-log p) := exp_le_exp.mpr (by nlinarith)
    rw [exp_neg,exp_log hp'] at hq
    unfold wp
    rw [div_eq_mul_inv]
    exact mul_le_mul h2 hq (exp_pos _).le (by norm_num)
  have hb : 0≤wp n η p := by unfold wp;positivity
  have hl : 0≤base n p := by unfold base; positivity
  have h₁ : base n p≤2*log p/(p:ℝ) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hh) hp'.le
  have h₃ : base n p * wp n η p ≤ 4*log p/(p:ℝ)^2 := by
    apply (mul_le_mul h₁ hw hb (hl.trans h₁)).trans
    exact le_of_eq (by ring)
  unfold score
  have h₄ : base n p/(1+wp n η p) ≤ base n p := by
    apply div_le_self hl
    linarith
  apply (sub_le_iff_le_add'.mp ?_)
  rw [show base n p-base n p/(1+wp n η p) = (base n p/(1+wp n η p))*wp n η p by
    field_simp;ring]
  exact (mul_le_mul_of_nonneg_right h₄ hb).trans h₃

theorem profile_score (h : Profile) {n : ℕ} (hn : cutoff≤n) (hs : Squarefree n)
    {η : ℝ} (he : 0<η) {x : ℝ} (hx : 1≤x) :
    (63:ℝ)/64*log x-3/2*log (4*(n:ℝ))-8 ≤ ∑ p ∈ ps x, score n η p := by
  have hh := h n hn hs x hx
  have hi : ∑ p ∈ ps x, 4*log (p:ℝ)/(p:ℝ)^2 ≤ 8 := by
    apply le_trans _ (sum_loss ⌊x⌋₊)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro p hp _
    have ht : 1≤(p:ℝ) := by
      exact_mod_cast ((show 1≤2 by decide).trans (mem_Icc.mp hp).1)
    have := log_nonneg ht
    positivity
  have hb := sum_le_sum (s:=ps x) (fun p hp ↦ penalty (n:=n) (mem_filter.mp hp).2 he)
  rw [sum_add_distrib] at hb
  linarith

theorem profile_prime (h : Profile) : PrimeInput := by
  intro n hn hs
  let t := log (4*(n:ℝ))
  let η := 1/(4*t)
  have ht : 38<t := (log_root hn).1
  have ht' : 0<t := by linarith
  have hp : 0<η := by unfold η;positivity
  let E := ps (exp (32*t))
  have hh (p : ℕ) : p ∈ E ↔ p.Prime ∧ log p≤32*t := by
    rw [show E=ps (exp (32*t)) from rfl,in_ps (exp_pos _).le]
    exact and_congr_right fun h ↦ (Real.log_le_iff_le_exp (by exact_mod_cast h.pos)).symm
  have he : 2 ∈ E := by
    rw [hh]
    have h₂ : log 2<1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.exp_one_gt_d9])
    exact ⟨by decide,by norm_num;linarith⟩
  have hf : ∀ p ∈ E, p.Prime := fun p h ↦ ((hh p).mp h).1
  refine ⟨E,he,hf,?_⟩
  have hu : ∀ y : ℝ, 16*t/9 ≤ y → y ≤ 32*t →
      63/64*y-7*t/4 ≤ ∑ p ∈ E.filter (fun p : ℕ ↦ log p < y), score n η p := by
    intro y hy hy'
    let x := exp (y-1)
    have hx : 1≤x := Real.one_le_exp (by linarith)
    have hsub : ps x ⊆ E.filter (fun p : ℕ ↦ log p<y) := by
      intro p h
      obtain ⟨h₁,h₂⟩ := (in_ps (by linarith : 0≤x)).mp h
      have h₃ := (Real.log_le_iff_le_exp (by exact_mod_cast h₁.pos : (0:ℝ)<p)).mpr h₂
      exact mem_filter.mpr ⟨(hh p).mpr ⟨h₁,by linarith⟩,by linarith⟩
    have hh' := profile_score h hn hs hp hx
    rw [show log x=y-1 from Real.log_exp _] at hh'
    change 63/64*(y-1)-3/2*t-8≤_ at hh'
    exact le_trans (by linarith) (sum_le_sum_of_subset_of_nonneg
      hsub (fun p _ _ ↦ score_nonneg n η p))
  have hmain := below (a:=63/64) (b:=7*t/4) (X:=16*t/9) (Y:=32*t)
    (by norm_num) hp (score n η) (fun p : ℕ ↦ log p) (score_nonneg n η) E
    (by ring) (by linarith) (fun p h ↦ ((hh p).mp h).2) hu
  apply (below_numerical ht).trans_le
  apply hmain.trans
  apply le_of_eq
  apply sum_congr rfl
  intro p h
  have hp' : 0<(p:ℝ) := by exact_mod_cast (hf p h).pos
  have hw : exp (-(1+η)*log p)= (p:ℝ)⁻¹*exp (-η*log p) := by
    rw [show -(1+η)*log p= -log p+-η*log p by ring,exp_add,exp_neg,exp_log hp']
  change score n η p*exp (-η*log p)=wp n η p*log p/(1+wp n η p)
  unfold score base wp
  rw [hw]
  ring

theorem conditional_profile (h : Profile) (h₁ : Prefix) (h₂ : Window) :
    type_of% @OMA.S_oeis_a393710.main := conditional_prime (profile_prime h) h₁ h₂
end TripleRoot

namespace TripleRoot

abbrev Bank := ℕ × ℕ × ℕ

def coeff4 (p a : ℕ) := if a<2 then a+1 else p+1-a

def slice4 (t q p : ℕ) := (t >>> (q*p)) % 2^p

def rootBits (p : ℕ) := (List.range p).foldr
  (fun r b ↦ (if r=0 then 0 else 2^(r^2%p)) ||| b) 0

def bankCheck (w : Bank) : Bool :=
  let p := w.1
  let qr := rootBits p
  decide (Nat.Prime p ∧ p%2=1 ∧ 2<p ∧ p≤157) &&
    ((List.range p).all fun q ↦
        let row := slice4 w.2.1 q p
        (List.range p).all fun j ↦
          !(row.testBit j) || qr.testBit ((j*j+q)%p)) &&
    ((List.range 4).all fun a ↦
        let row := slice4 w.2.2 a p
        (List.range p).all fun j ↦
          !(row.testBit j) || qr.testBit ((coeff4 p a*j)%p))

def rotate4 (p u o : ℕ) := ((u*(2^p+1)) >>> (o%p)) % 2^p

def tiled (B p h : ℕ) := h * ((2^(((B+p-1)/p)*p)-1)/(2^p-1))

def coreRow (p k a : ℕ) (D : Bool) (sq lin : ℕ) : ℕ × ℕ :=
  let c := coeff4 p a
  let v := k%p
  let r := v^(p-2)%p
  let b := if D then (c*r*r*((p+1)/2))%p else 0
  let q := if D then (p - b*b%p)%p else c*r%p
  let u := if v=0 then (if D then slice4 lin a p else 0) else slice4 sq q p
  (u,b)

def unitRow (B o k a : ℕ) (D : Bool) (w : Bank) : ℕ :=
  let p := w.1
  let u := coreRow p k a D w.2.1 w.2.2
  tiled B p (rotate4 p u.1 (u.2+o))

def b3 : Bank := (3,0xe,0x522)
def b5 : Bank := (5,0x19303e,0x64992)
def b7 : Bank := (7,0x6122584661fe,0xd1a0b16)
def b11 : Bank := (11,0xa5078e063305a186c93a1718932ffe,0x475712e223a)
def b13 : Bank := (13,0x8c59992496427c0e36c2b51a581e1a05c788c33ffe,0x4f258693c961a)
def b17 : Bank := (17,0x6859c243ea15836c3c30e4e721d2e1c03b1323ac3513f216668c48d93c90ad462947fffe,0xd18b68c5b462da316)
def b19 : Bank := (19,0x1bd80acd4f090fa2d14742e11ce2296942ccd3324c85ce8da05a740bb0db0f2853c8f13cc0ccc3c31631affffe,0x615e53d4327a8630af2)
def b23 : Bank := (23,0xdc03b10dec2385a1c14fca04af526873851e2479b285349b0d905e1e8e25a479d02e434f2c1cc0cee8a517a93254176e871926334662da63197b060de2b351fffffe,0xf59941eb3280299af05335e)
def b29 : Bank := (29,0x1b52b61ad0f0b53e4849f089e7913d22112f8476e21c9e01e4f916689cb0ccc35f1a058f2b94a75075c3ae0ce0c1cda6e0765198fc660ba185d3a19e61628ef71405ecde8171248eb346d8b231d0b8cca0fc14f2a4254f645289bcb462d3235b6b1106bd60bffffffe,0x6176e864f448bc985dba193d122f2)
def b31 : Bank := (31,0x4b2f4d21c952a4e2273ce45a61b619453999ca0617fa18fc05a03e372493b03559aac10be1f420f4992f1b0b8743706b9d60e4e8c5c93cc8133dce14a1cc9f108f9633c0f3128b99d142c6b58d0d44f22b6d31232dc49bd923ab601b57831f8c1994e1ca6ea166857dd400aec2e9697478b0c347fffffffe,0xdbc57091b78ae12090ea3db121d47b6)
def b37 : Bank := (37,0x86cad4d85a706f60e52358786b16621e78467e4b12349e35b30cdac281bb760579a542a59c3c53328f1a4ce07325e3d400af1ec0799e037f446188be48ee977122fa30317d1af0180f5b23f0c3f12298dfb19419717a3a61d4b24d2b85469e58a98a7d0be5109eacd5e403c6db63c0e892d245d9d3090cb9ca22fd114e6e281476798a5e9466615b0da86e095fea41972718e4e80d973a6c1e99090997d670b439a8a5d81ba53ffffffffe,0x4d0ef70b25978847a69343bdc2c965e211e9a)
def b41 : Bank := (41,0x413bcf7209c96324c693e3dc408ef18ba2b0d45d3da2285116fd229db944b1dd6409aee1c384f21c3b959a0166a7a24abd5245da0bccf4169485f9fa128ceb07835cc716d42b68e0ec59e68dc039d909b9c375a0cc16ba372381c4ecd0f9a167c297346062ceb3254b4a933c1d6996b83043e5e9f0876e1891876ce2354ab11d9e59189a7936a26d915b01d3d9bcb80d464fc98ac28bf18fd1403da9256f06d601f806b7160bb741a3bc64a5263d2650ffc2991433969cc2ba87848785784eae7572109e86d85e47989861919ffffffffffe,0xd9c15a839b6ce0ad41cdb67056a0e6db382b50736)
def b43 : Bank := (43,0x38ae5a751c06a61fe1958f862999461f897a3317a446eb2184d767444f87c88b28c27fe4315ab44e1c8b57943ca53c298659733a698379a10859ec7d2252912fb0d8cdb31b08aad3332d540ec7492e3706849bf6485843b781edc2048de79ec48ce3436c2c738535b36b28779c124839e913cb874f22eace06073565ba921257680d53e7cab011db502b6e2d64ec03726bbb8340b0777435c5a3ac2f302f33d033f016af5680e4ec71238dcb96a13c8569f4be2011f4bdb08b9d10da724ea15c938d1665a668b7d88a31446f13855faa1c983e31e31f04cba0bd05d30c1f94a7e0cffffffffffe,0x6b10747dca529df17046b253be2e08d635883a3ee52)
def b47 : Bank := (47,0xd63d108bc6b1d3d03302f2e30b5c993ad0c1c4dab56c8e0428fcf3f142682937fb25051d469a5962b83d1077b822f0bb4616862dd046a97fa5588c6b417e82d63960b9ce741a4376e09076ec7c465a16988f2b90bc3d09d589da38716e449583b6dc1a9032d7c0fad3036378241ec6da4abb037549734dca053b2c8be624c919f4e41b1db8d827ee28649851dc05f4cf32fa0143e78079f0aeac643c2635627c668598f9068a579ea5167361b80761b3d94395a9c29ba7f103023f948d35999acb17105d5eae8233f21299484fd9953c48f2a6486c979e93610e0f32d33c1cf8e62814671fab21ccce13570cba9695d30fc8ca8c54c4f218e9bd97185e8d11ce22c5fb5814f281ade5dd24092ee9fffffffffffe,0xf795c9b15841ef2b9362b08021a8d93a9ef04351b2753de)
def b53 : Bank := (53,0x32ba780797531a33349f92ccc5396513b7229a7007ac67e635e03e6c0e529c0d9e122b2f9f4d448cba1f400be174fb0963c3c690dc34fd06182fcb1f9504b0d20a9fe374463188bb1e7e194992987e4c529b9276528dc83ab696d5c133cc0f1323c0cf6a0a5799ea5057a3158b346a317a9c0bd9bd03953675b80076b9b1dc3e500a7c3b89f78921247be431f6550aa6f8c0a2d6f33dad140ae98399c197536c7121e1238dbbd2e2891474bd0ace957aa5cd4104dee8177b20bb92603f0192778466f969f66210c3ae2fd1d70c17bc0b24d03de8e40b73f3b409c2ad9e86179b5406c4ebcf5c8d802d10dffb08b4349a74618b964baacf10908f355c1dc59b668ee097d86442261bebb18d15ea2c6364e127b0de4872c372a34b153b0f42d1d18b8b42f6d223e1f112da644c5af5a3226f28e12b521c53f0d770a50eeb0c5a25c9e4e9169ca0f656a6f05332b9837b067530d2b38661cd4b3ffffffffffffe,0x69147e67e28964b75c0cc0ebb49a451f99f8a2592dd703303aed2)
def b59 : Bank := (59,0xaf22b0e70d44f5086bba1ce177584e547b60606de2a63b15e32131ea37051f328e714cf8a1a360abb7541b16cacb6660666d3522e01cededce01d33860df42fb061c93271477b8a3932da988f264f1195bd046ca7f94d882c37c6d1248b63ec719d112fd222e63fae69060609675e0d6d0bb3742dac0c963e25a47c69316612d787ad219ad2e98cc9331974a2e4275e1eb909d01dec74182e37b81e96d190262da5e118d06fff60b1899ec8d940a6c4de700b9fa3c5f9d00841af5733abd6083f134c19832c8fc4393c39e70f27082e9c26db64397404a34fe49fcb148c605f959a9fa063a6de82a1505ed975d4f029940f2baf49e66285199e4be6d42339cc42b6649fa8f003c57e4886e9e581a7976173506ad32d582b3dc8d3c1683cb13bb2f06352b183d37c04577a5eea20399cb17c00fa34e6f4b3aa40255cd2fc71ba521297638f07446ddbb622e09daa2b23135156e3ab5308f10cad5dfb08929e524437c7aa9493c92955e050fe994a65fc28f12296b9d69448e21c5de2d1ee8e13615a875ae15a869530cd8fc6cc32acdf0429f9420fb3f89617123a1a47f167a60bd065e68960dc27b790ec1affffffffffffffe,0x456c4307cf72575752779f0611b512ea4ef3e0c236a222b62183e7b92ba)
def b61 : Bank := (61,0xa51c19dee60e29597380be97d01ce92d39e04cc81e72d6ce93815a81c9737d1909e2d1e4262fa99ac0f9f03599529c8b98fc6744e518efc9500a93f718982b78d2c7b5065aa146cf6f3628550e54d6d86daca9c0e59056bd6a09a73f472126192138bfa46473c93ce2625c9d1be8005f62e4f36151ac358a86cfabae50c0c29d7566134ddd0bbb2c8628f80d733ac07c57712bc300c3d48ef79622c9e4d11a7a2f0e73204ce70f4f2e96684859a5d39bb850799e0a1dd863bb24a14937719c8778b0f0d1ee13032f856b5a87d306e43d2e2474bc274f50d75122bac2bc1b429dd6bb942d83a0cf8d32c7cc17052371d7eb8ec4a00d5db07f836eac02ad9688f1169b54cb7e2a448951fb48cb42ace73542d331e266d2d2d991e2587e5630c6a7e1a06c1acbcf4d60d873b928e427149dcc3865da8c56e987181d8a7a65e51b81f8251a9fe56290782de399a599c7b40df440c5e8c08bedc22bd3606cbd443c45b18afd463688e9da670420e65b978a29237fb125147ff089a4625910ff32b5906fd826b5317d309524a90cbeb8482fcf3cfd048622c797e07e9e3441ab3351b62b3356192e87a425e1749b604745f3e8b881bb657c406023ea6dc4f6dc1320edbc890437ba3c5dec20bffffffffffffffe,0x4760cb5fad306e25c4f9a502967c8e91d832d7eb4c1b89713e6940a59f23a)
def b67 : Bank := (67,0x3826ef15a8f7641c06c3ba12fd21770d8f6031cd2f4b38c06f89d0ab2f3d3542e4443456fca53f6a2c2760767a186179b81b2a3370cb6d30ecc55a9c700dedec038e5796b4e88661172d6987f28e0d4ac1c53f836245bac635da246df658a0bc0f41469bf0d38159ff9a81cb0e99a835787ab056652e9bc48696123d9746ac97988c467a4d58cbe1da84215b87d3041ec77649bb8de08ce74a0b36cd052e72260bee2ccd1df4193797087324ce10e9e99254b0efdc34a926092b679e079e6d4905b408bf1e3f440b680758772db4ee1ae001a3e55cccea9f1601fe32344922c4c7f99b30b41ede0b4336762df7101808efb46838c566cfcd9a8c70e095b18f9f18da907cee3d0152a02f1dcf144bd9f00f9bd22894a278f9867c7914ae3b1275168ae48dc67847136e1db238878507cc4ebd7233e0a135f4a9c00e54beb2d392f9849219f49ca237d50ec0dc2afb104babb42c342dd5d27066976b035ba5983df860b99099d061fb94f23a68c59713ca797ca0e518a7053e9f4335f844887eb30bfa8626a2f4564615e57bc9148c4a24f7ab8a0329fbdf94c0519c4816becdf5a048ed129cda1f85b3948bea96c9d002e4da55f50f94b4662d29f0afdc4c8b484b44c8ef34cd681d6b816b32c4eb636c408db1b5c8f542589e791a42af6465d95c30ea6e989dc506f2a654f60a3a33d12595ea6922f30e4e8a84ff21517277caee08878441dd4f06ace362f46c7356194c4f0eb35c3c8ca481dd0d37ecb0bb810f6ae32884531d5bcffffffffffffffffe,0x6b38503744fd78ca5298f5f9176050e6b2531ebf22ec0a1cd6359c281ba27ebc652)
def b71 : Bank := (71,0xf56148e69671286af103abcc69e58cf57023005f5d6996bafa00c37c6e520cc129d8fb051ca768b9d16e538a0fe1c242edd090e1fc1ed58df0000fb1ab79b08a56c6fd8da944341dbc39456a29c3db80658931f5ebe3246982b27a417a5e825e4d596288acdfecd4451a434e2fcc46233f472c645942acffcd50a689ec8c2a94ff295431362d15d234fcb12ea2d09d9845f0f0fa219b9710b6519f3e629b42305add0e366c70bb5a02e60769b8765b819d09bd0ab8b0d1d50bd96a8333d2e1d2f33055dc7d910742e089be3b8fdd421d02e10aefc484fea3a2645c57f21195aa78cc0cc7956a6eae2d960a5069b47560551eecf03cdde2a83240c7eae6757e30249d8d14eb8075ca2c6e1350e3ac7e35c70ac9eda068e6319c5816dc2d2729dc93b94e4b461cbd954924aa6f4e1f29ba8255aa415d94f88d4d97e01fa6cac44e622f1279e48f4467162bf325212933f51a2d82fbc21843df41b5a36bb42c30d0b75b1405727353fcace4ea06e19456f123da8a61df3690f82a541f096ce33bc905d32e824f733874c457d0bea232e192dda3813f20716ed2cf1170dac35b0e88f3eb3c2cc8484cd0f35c2b791f24624f89ed41d134b5e211eb4b22e3c636065bda606c63d81c4b5abb756b48e07583ccd42f42b33c1ae064d3fe121ff2c98138ac03cf66f3c0351deb839c990264e7075fa9e3d8116881bc7958746ac9e619e4d58b826811caf7ef5388165fb498362311b064b7c4379d24e9724b9ec26df21e051e281e13ede9f921b0c30d849f97ac7381937b260738d4c12e4ceb6d732748372a2768cb34c5b9153ee1b5d842421bad877b05ef8d0842c7de837b9324a2e674524c9df994227d2d2f910a67fffffffffffffffffe,0xfdd371ad1d29c4d101fba6e35a3a5389a20008b2394b8b58ecbbf01164729716b1d977e)
def b73 : Bank := (73,0xdc2b12da316d2350edc8f72a28a51454ef13f1a14875d2eb84a163e5378a64d0b2651eca7c117d96a315a6fa20e68908a9fdbf9510916fcdd24303f03092ecf9c909d4dc93b2b9093b1b8d9d047882e6c763f1b3174381c2e8cd8f13740eb5b36b5c0bb21da9ce8130c817395bbfc4b80b586b40748fe139f668b18d166f9c818a755b7213b6ab946126c34f5891af2c364b7d3027e1321f9032fa354700f799ef00e2accc249f8c5e8c7e490cf5223893dfbc91c44ac50f35c8f4bc4eb3c285a1a8efc243f71585a24ba3a722d1397174967bab0c8909130d5de764fe018acd4601fc9b8bcc5a2dc3b45a33d136c60faa80557c18db7f505b518618ada0afc92d7a333873317ad2406724f1ebd78f24e602567b8394ca70779a90d6b2c232f4c434d6b35da7e30848431f96ea3c15f62966946fa83c0a6ce47d40af89cd94781c548f969f12a381f1e006dd6b5aed801e38407ddd1668bbbe021eabc8c459e688c4f5595e8536b606d6ca17a8f61eb6104821b5e1bdc42e27dcc33be474230d61cb62edd1b4e1ac0b2d9f32a054cf9b4d0cfc34d60cc1acb0fcc23fda158181a85bfc4d11f4ad70c3ad4be2287c7110de97b088e3e3114a1b4dfecb614a23ea68669b00d9661657c9327c2aded50f932497dda30456a20c5bbe8a42a7764fc9bb9509454e696683c1669672ad38da3287385316c72e069d0df4f2fb0b96047540d3b2b5372c0ab9e38c9c12ff483931c7322e29c2ffd0e51d13034ace3d999bc7352c09e17421d7ae10ba1e599d5951e4278a9ab9916e9109cffce4225da0c1a73e836c17ce5833a7a04999ce66481797b924a3b3a5cdc5249d01997da1ad616fa66071d53af82041f5cab8c813b8ac7cf8d477205b1127c3cc33c3e488dee155a90ccc256aa1de1ee6e85402a1767787fffffffffffffffffe,0xf59163a13c85c689af7ac8b1d09e42e344d7bd6458e84f2171a26bdeb22c742790b8d135e)
def b79 : Bank := (79,0x41b37a30bfd0c5ecd82125ba35a89e456b176922d2df9818661819fb4b5ae205b436fdb0b6811d47d844f5c9093af221be060b7397173a3a73b418fd0670d44db22b0e60bfb0c19cf66859bce60c3417124c7e6f67e3248e8111e62e936db25d19e222b30a90fcbd3f0950cd439469147d7af8a258a730ea84ed939c9b72157087667a485d2e849799b8de8ba58615a861a5d17becf684229b651085bcdc1dde2d4159a82b47bb871c3c0553bf72a80f0e328fa19a5399ca5985f140d74f88ea495c47cbac0d06513ea79e57c8a60b0449dd752e1d2baee4881f1d356a099056acb8f82b602e71f87e39d01b53083ed8d69996b1b7c1089ea6a7360c1b39595e4032b564bb99dd26ad4c1df4c08da54a96c40cbef056d6638d9b1c66b6a0e4a122ebfc0ff5d12149ef51c02cf81f34038af64da0f2a96b5a553c16c8e6eb34f01080f2cd767710d6db151e2a36dac23c2653dbc19983dbca643a2c7eac1a4960d5f8d14d148de2d8f1b47b128b78da17434e1cb0ba16c737cc4b207a5e04d233ed9a3835cbc84f4eb07164875dd135909ac8bbae16b44b69eb0035e5b48b53ac8f227542ae44f135db31ebe01932601f5e334a7fc9c4a80152393fe50c46c4abbd2f7548d88c2109e3fd1998bfc79085a76bb0364309b0375b9731e69911af58899678c8d3320f6c3f0dbc1332c2aa173f8c2431fce85546a1d39b2a4953672e1583a0a3f63969c6fc505c625ec0a6ead5d940de91cdea601a97e9580657b223f341c35ceb0e0b3f13e0644a73cf3ce522607f232e7d36001b2f9d313ccd558720ff04e1aab33cdd129179867a2522ecf8520b5cd3fcb3ad04a1fa71dce4140a09cee3973bc90e4c87e1327093ddde58d5946018a6ac69ecc91ca07bb9dde0538930b89f54bc408f4abe474f086e341bdbd82c7610e28dc54dda316eca8ec5368d1cc2579ea4338b16fd6a83e1892461f055afc2de2af988119f547b43f8bd22770003b912f47cbd0e788476e211e70bd14129e19fad7e61e520afa329c549a592a394c5f93a1dd32878532ee17246dfa82c1c6383415fb67ad0593b11e2372682d7fffffffffffffffffffe,0xd9e97ec3155cf205a191b3d2fd862ab9e40b4320985a04f3aa8c37e979b130b409e755186fd2f36)
def b83 : Bank := (83,0x86c85efb1428df7a13610a0f289b5dceeb6453c14e2c2dde0ce07307bb43461885b6ba2edd175b684606ed8bc8a1998513d1b767d3059ad21ce12d66832fca32684fea957f2164c522e6a27da4c0c96f9159d3bc5b32a98181954cda3d911cb3c687b7858f34e221355606b8dfb1d606aac852b1e013ededf201e35283feb4310b24d08c2d7fc6a1132fc1e79e0fd32215de91c5c15d0ba83a3897b8bc848b9cf3ce74484f44c17173d60db06bce8e8316a38930f6b5bc324715ae3235dc790909e3bac4c7879536521bf6129b2a787347e0d6e281476b07e2c9ebaca818d4ac6054d75ef1af44415b6da8222f58e7f10d2299e1e6512c23fb08b258f7724eef1a4d1091c9d8171db6e3a06e4e21696a9f9906099f9569686332beb0d122c35f53318684f0a599ff99a50f2160634a4d76f03dbac94b181cb9fe2504920a47f9d3806d61ce6ae1d59ce1ad835f250d3ac4235cb0a4fa844c9a7d6e31daf964c88cabe38541b6d82a1c7d53d156867361e1b3985aa2c07d1e74cd24b32e78be017c795488b4b444aa78fa25a0ef1b2a654d8f705a59ab01da47ad7896e035644b823b0eaff570dc41d20182fd4d6cccdacafd060f4d31a4e84f217258cb2facb46e66d002d99d8b4d41539b63d07e0bc6d9ca8708a73b25b87693739443e48138a3bf9fdc51c8127b38eed21540aa12ddc73498bec749942992e37d191527d2e6d400ad9d2f92afb7819a8330cc15981ede21f75591e409e26abbe1303534e5d6996ba72cac0f9e5701b9a0167603a9e7dbc541b846f621d82a3dbe4ea103af8c7d70215c9f96722bb12a548dd44e69f52eb73b00480373b5d2bfc24ea6a1d0b85657243e4df98c05e8c5e80c67ecbe216727c94293e4e68479c996178e8cc5c7a1a64ed9acb147c4623e28d359a6ac7f0e890c245c3f8d58411ebc91fa5f893d78821c4411f3b4fcb73e2088ed52988b7e2647ed1194ab9e006dcae5e9d4ed801e467ba12b866661d485de6177a0498f4ccbc64817ba3f60369c98619396c06fd99e6e85686185a85d9e6724ce3452b7ed4a2c7324e436fdd050b4282efdb09f62e52828ef71414a746e701c3a94ededca570e03b93dc8e1147e288713bc99760c2bb497a4b750c1ba06add47823fc41e2bb561e8b549330f3c3324ab45f5c66f40347e2c02f663a8f432f06f8847d83d30bcffffffffffffffffffffe,0x4d0e7501626e5fd463d3565e315fd3b23405738592cbc62bfa764680ae70b226873a80b1372fea31e9a)
def b89 : Bank := (89,0x4199517be1ce1f7a2a6609c6ded1060d66b0608b7b63e46113e9eb8c75e5f221898b803eb6b99099d6d7c01d3f4273c2b20cc1350f390bfd051abed13c3c8b7d58a0b1db7b65121c0e1229b7b6e1e27945f1460628fa29e47b979a40ca9e85e54c0967a7a2f57180d6996b018eaf45da9dc162da4096d1a0ee56f43a36a923af5c4956c5c2cc5bdd5c35400ab0eaef68c7da5ac46193c986235a5be2fb9311e32c0d31e23277d031f0a88b7d9bed1150f8c377099ea19430a615e643bbb400ccae3f5afc7533002dd2aa0a7e7392739f9415529f5120e3705fa0ec7048afbb0e3daccc8004ccd6f1c37c16635ba84bd215dac6683c41efa4cd4ad4acc97de0896e82462dbb9ddb46241768ea16c2633c78f3190da15dfc86b126aac355648d613f1f37595b801e0076a6bb3e01f9471d4d969b2b8e29f80d48e0c177dcefba0c1c4ac293aac1c9fa5f938355c941375c3a7622d11b970ebb205f03257ae60675ea4c0fa334f322e0b4fcb41d133cb23cb517a131c38c85e8ad3cc60e2f37a45e897b3d1c18963bd6364b000d26c6bdc6b2964cec70bcf438dcc9a52561f8db8cd00b31db1f86a01cbf9156c618daa27f4e0718b37c445e07a223ecd18f7d50db13a88457236c2afa09a392ec9f18f93749c590f4b34ea0f4c0cbc15cb34b91c669f3528914acf96638b5da474903b337024b896ebcd1b5987f0180fe19ad8b307e872c891dee244d385f87cca95921cd9b3849a9533cc144f9dea07815ee7c8a0d9a74271f2a1854f8e42e59f12904fd1cbf4e2fc8252385099cf51f999f8af3990a0cee2b24706cd8389351dcde734b0575c813aea0d2ce708a53a6bcda16cf59729446d74f10e53168ca708f2eb49c6e09d945b68a6e41d8e5b64fe14832bd4c1287f26d35cc23d21e5e9e12f10ceb04f74f43ad090b5c2f2ef20b983a8f7254a93bc570674210df37b05dba0decfb08408cf05abf16da3f5683cc40a3ea7dc09198903be57c53372cb01b0efdc36034d3b23370d2a3f9189fc54b0ecc0503e59bba92577669f0287159d284363fc6c214b9a8f361771844bb748863ba1b38e8900f3fda5bfcf009171295e426868ffc585909ea5736ea80a9c96939501576cfe32acda458486896cd531f8b216bfc88e7113fd684d126ae67610b6db421b99d59192e4ec6aac635563727498c163d02acfffcd502f1a0c2c487544e9ff9722ae1234c075e307b5926b7831eb80ef7446a690a950965622ef74e541b6e1586a1db60a9cbe9ed439e11428879c2b7972b619f4a24edc914be61b514520f4a5f36cfa52f04a2baf5844d342790b2c886bd78587bfa07324ce05fde1a1181b84e5a75eb969c876067c82458da9e6795b1a2413ffffffffffffffffffffffe,0xd9e1dc81535aca813b879b6cf0ee40a9ad65409dc3cdb678772054d6b2a04ee1e6db3c3b902a6b59502770f36)
def b97 : Bank := (97,0xdc8bacd28f0303c52cd744edc3e8c5361a724e586ca317c3f68a0eb72c11e20d3b5c145be515ae0674cf0f32e6075a8a7ec885aaa1f649be1556844de62eef971804c32018e9f7746fc254259967ad79a6690a90f9c2b5db01e2c634780dbad43b1987f4ac10cfcc20d4bf8663f10c9d91d8ea571b89b9308f12ee2b4eda01e016dcb51dd27d1c40e60ade67b50670238bff44e24857e1ce1fa8491c8be1f559030ecf66f370c09aaf838f9aa3704b61b483b1567c712ec2c67b1f000f8de634374b7700dc70f6c84dbc38ec03ba362d19afa2342c45f598b46ccc6581faed24c92dd7e0698c9d6dae84233666cc42175b6b852c0fb9b0bb4b743677c0d285a3aea4b0e624670d2575c5ac41d5a13edccccedf216ae0887831515b57a65eada8a8c1e36cf58349c80fc04e4b06bcdbc8252f36b1c7e38d6cf4a4131f73b0c1ac29250d60c373be777a8699382c9341c99615eec923f929a71ab56396527f1240463d55da3e5a7c5baabc62035c8e642495f3ea49099c4eb656891be45479e2a27d8916a75f4d04b93d400af27482cbebbcc6f4aab2c0034d552f633d223bb74b254618a934bb77117a1e14815f730cefa8128785f9f1ef3006a532958033de3e616d5232f9ca99539f4c4ab6822ad385b3b99267736872d511dcac0b6b074f2e0d6d0353b8743197f4a5532a94bfa630b82522cfa14f6bd6f285f344a40d091b8e9e6b359e5c76242c6904567ca6e59a7653e6a20974d39f58ec2a0150dc6be72ca03f5a6e1d915a89b8765afc02f254ff44c82104c8bfca93d75ee2dc840a1f850213b477af316c995942f33d0a6a64da338add0a4127fa5fe48250bb51e93ae47a8aa1e1545789d7259fd12badc8430c213b5d48bf8c6a60c57e8d4ac5fa8c1958dc48928accfec37f335149123c19b2dc9d712d23ae4ed36608a7fc6ced0680160b7363fe50d5c09037e72fd39fb0240eac6f136175ea181857ae86c8f61858dcf61ed122de1bcec68607ca75c14ece0737283ae53e01e1279f418bb7460be7921e1a102ba7d76518a6ebe5d4085dacfc227914738a27910fcd68413fb429be0f07d942dfc823a7a2b903d58306af02751797d10f732b91524a89d4cef08bc3b310e43977fba709c23370935b78aa05bd0bda0551edac8b9b0deb14437b08a35ec3674718980d7b725a4edeb01918ed31cd706683bf705983ace32836d091cead8f1b573890b6c357d36230d21ce12c311b2fabea3f34bc060bd0603d2cfc5714e705d247cad4f892e839ca70d21cb3e22bfd447cd384b0ca149b45cdc3ff0ece8b64a1418fb3cd15626646a8b3cdf18364951c198f5ebc660e2a49b65e6d3c5917108e89a3cb67a4641cc07a937ffb25780ce099b3d0716216ddbb68468e0bcd224e60bc7ea7395f8f419c9109b2e700a7d6f6be500e74d908d443ac6e96b5a5d8d708ac59d21e8e3e88a5117c71784b9c442ebcde21f3e11ecf5d0888c5b0bd13d930c9bc8bd0da33bbc3123e28333051f1230f77ecbc05cb4e542a72d3a03d370caa496321bfff6131a4954c70b0a9f3bb4c032ddcf950d0c850f2fe8c594a68c5fd3c285a079e732a4b81d254ce79e05fc8bb2a0629ad6518153744fe0dfa2368e66066716c45fb07fffffffffffffffffffffffe,0xf5b145a3b033cc0dc5a28daf7ad8a2d1d819e606e2d146d7bd6c5168ec0cf3037168a36bdeb628b476067981b8b451b5e)
def b101 : Bank := (101,0x1144be63077f3fb8319f48a219a83f6e8da419825b176fc1593e7743d5488986444aaf0bb9f0aba9b810e57c3ea7081d95d53d983a5ce2e02d01d1ce97066f8f32a9f0152b6d4a80f954cf1c81be58b1fd14a2fe3469f6049a51308b7d4dbdb2bed10c8a5890076877db5c0eb6fb85b8025f19e968d066a95660b169798f0e52d106477fb7fb89822d29c07d61717188ddbb118e8e86be0cda8737a3921212717b3856cda42e08ccf56d9b6af33107425dab23fc3e19201261f0ff135683bb371b853500aca1d8ecddc3ab0fb2504ace1cd482937c357e2571ae120bf6fd048758ea4707bf498d9d060182e6c64bf78771416a256e1bd876a456828efb2f270ed8a3003146dc393d37b452e50662f8f1f4660a74a2df26cc578e52902529c7a8cd93f29dc3631112ff4888c6c3b94fe558c5a19cd806ce6168c6a9fea3055207e7d9be7e04aa0c5723cb3837d1b430b62fb0734f118c08befd4b342cd2bf7d10318f5e72414cf11e23cca0939ebc3e554213b27b0de4dc842aa7cd686c611a7aa795796218d85aedb2c626be2981947d64634db466437d8652a3f152986fb0999e9b1615dacd204b35ba868d972b24f2d19e54cca9e62d3c93504b88a29fbce8173df94511d23a87ecc927462118b924cdf8579899ebaf215c03a84f5d799191c9b1875af09b643d6b86364e1dc8f0f5126d18b648af0f13b8ba4af760a1b52b6141bbd49742d72e8a88bdc93bd115174eb401972f535761321bab2bd3a6062feb9ac592900949a359d7f445f56e4ca0147f8a014c9dabe9b84e4b7ae4c1683275ed2721d2c8d03bf8e1a4961c7f702c4d62f7c4d0a47e247e250b23ef44b8324f99cf0a143ce67c930758fa59dc96c3801c3693b9a5f120f464a1af73b73bd61498bc10d071c6e037adb5ec07638e0b3acc650f42ce9e5cd0bc298cd6220afb58d538f1cab1adf5044c7a483de47917a2789ef049789b2ca337a8383c1c15ecc534db09e1deb71017fa023b5ee1e426f854d3ae2039c0475cb2a1f6cacf9612e846fd885d21a7cd49164c7842ff55aaff421e3268879003caebbd332f75d4f002784a9ca984fb31f8cdf2195395219bcd20ccaa7b7954cc12cf6600373d3614fca53f286cbcec03676902c5f20f3c13e8d025b9b8612d5cbc5d70eba3d3ab4861127cdf923a3132317127ecf9216e4f225d458c31a2ba44f276b8ed004dcd3b73b72cec802dc61b47c90ddac86135bb093e2d8c102d37b19eb335e637b2d020f7ab8c45c251bd8a43a231d5ec4e3bb52d183b37062d2b771c87a3dbc6282a696541463dbc5e2063bae36e0f33c1db1d77181003d45df92cb42d349fba2bc035396e3045c8bf44e8831da72b8165b23df8e10871fbc4da681d72bb2228ec34b0dc5113753afcf40eca2659189a6453702f3fba9d6820d332d332c105ae577c28caa1b469ef7962d8553143e6a0586b5937cfb26b5868159945a477069f2a54f960ee25a2bcf528a172570c3a93a1452bcff3d4cc740f89091f02e332bcf18e580f6055fcfea81bc069c6794eacc1b5a44225ad8335729fd218dd947354cab38a6ec612e2cbd01f173cc633ce8f80bd343037fcae9182cd0625d4ffb03158634d87a13bdc85e1b2c61ab70153aeb7434cb0bb5d72a03a37c62751675294ae68ae463ec0ce815e1d25afd692e1ea05cc7e992565603c5a3c06a6a4997f6362893ce03def01cf2451b1b92a850bdb791f89edbd0a1549203fa259e4b8fc749e6917f011569b1bc2d033cc0b43d8d96abffffffffffffffffffffffffe,0x6372407967d56abe69e024ec64e46dfc34c154aa0cb0fed89c98dc901e59f55aaf9a78093b19391b7f0d30552a832c3fb6272)
def b103 : Bank := (103,0x624f965579686169eaa69f2461f3bb85686027390185a87773e2bbd14ec41c87e13823728bdd585238c3fd8cd86cc6ff0c7128443740726bbd696bdd64e02ec263429bf8d05d61ae82c7f650b1fe2c611867565a6ae61886347e3f58545e548b3344a9e8a86bf0b3e22a95c293fc943a95447cd130b86a33c27def90f31587432c71f76991d203c04b8996ef8e3b9171fc40c4b7b48c08fe3a2770d209d795c17fe83a9eb904b09c4b5b0c5764b349ba8c36b48e39c94c87a552e74aa5e132939c4a392c0f6afa857d5bc0d271481ddf0dac13456a2c835b0fbb80374d829e0b7ad7b41e506cbb01b20595129fcff3f948a9a04d82689ef6e22874b8511dbde45937dca900f962696469f00953bee524eb16174f4cbcba1a35c929c7d85a8447abc3d5e2215a1be24a73a24436d5feadb08917394b813fb6a703836c1c0e56dfc8194e41991bf6d122dbf626609ca0a0afccf498f24f192f33f5051dd7899e878068580785e647aec494c43f3df06660fbcfc232920acb841da4cfe1fcc96e0874d435c1cac8d843ffc21b135383ad87dd196231ba3176311a62ef84443b62a7dcac9353be546dc2201d76ba47c1a52960f8975bae027c2bdba2c34422c345dbd43e5bb497701a99932665603ba4b7430bbc0366acf6f3566c03dd0c644b09e740ebbf75c0b9e4348922b93e3582d724eb41ac7c9d45b2fa0c56a96c48da55a8c17d378e9e34933e2a0547cc92c7971819875716f4ba174bda3ab8660e84792b27956c36a9e4d49e217e05425ded4d3872cadee90a81f17c166e7ad14028b5e76683e8fb44d165adcc0c0ced69a2c8b72fce42daab821841d55b4273f5e7c9213d01757aba02f2124f9fd3531da00c7e97e3005b8cacb8052be3d33965e9a732f1f528038ec5572dd8500a1bb4eaa371dea9c41a8987ecdf8645608e55c61733e482fb168df4127cce866890b1f69ae72139d65be34245e9d2fa5942662466429a5f4b963d830e7b36528529b379c306f0ca59ee9911e46278899779a53752abda1bc50c0c28f616f552b09272b9e9a0ee7705979d4e4903f25c98c63e9025f18c64e93f0a46e25fe1698619687fa476250a7edc8f388940a4473c4edf94dadb3a22b9087e109d445cdb5a18ceadc9a6f8007d964ed5cc6011792c57b662f466dea349e887838b6441cdf8c7ece089b47070ee34182b6af66f56d4182c77188d4de5d40b679b40ae9ecac44b65191af58636c61af5898a6d66d1e11a36b89e475b1621e2d9f3348785eb047e20d7a1e12ccf88fb79851ea0cc15e2867b7c44bd0472645976f6e9a264e20bd78716e27da062d1816f91da387e2b24a1a17f8e71fe858524d47af1eba826584cc86990575e3d4819ab944df0f6f0fb229d59817f070538cab740bb54c728383ff6425137d2947e294bec8a426e26b448c1d4fdb6fcae0c48b593a8a7074f31669668cf2e0e5159a10377bc5d85286e8f7bb02161a381f98d433dbcc2b19f81c5867d656993ae0001d7265a9af9b22ea87e4c4679e62327e15744ecf7b20b2170e1c3a134137bcdde74994f0e6a005670f2992e7bc33ac32f645a31689bd30d730fec6fe4820c570ea304127f637f702d40679fa9257e7980ad03be9f215451b3399ccd8a2a84f964af767a84d190262c8579bbd48edd789c280acf35014391ebb71e84efae304ca14c831d7dc85ed498f0749cc6bd63392e0f192bba663da7c42430908f96f19977441661d8fac5fa35f1b8668229b1d42dd39711223a72ed0ae3634a337014da77ee5b280ecc52dda006b555bc7338f6aab58016c2b12a7959cc9f9339a9e548d466a816be6c74330b8d9f5a0559fffffffffffffffffffffffffe,0xd38fe2ddd484d37b5112e038d1a71fc5bba909a6f6a225c071a0b1c07488adecb212bbb47f1cb16380e9115bd964257768fe396)
def b107 : Bank := (107,0x8cf657e0eb620046d707ea6f3107edd2cf064117a20983cd2edf8ea9a9e4768b070e0d16e279595610343de72e457fa89d39ef0b0206552c3bf88c781e311fdc34aa67f23684eab043cf08355c85b13fcb8992e6715f402fa8e674991d3a3574535b047ad78836b28bab179c129d9b7c32814c3ed9b94839909f9e0532d27cf92d3281e7e4236b071f63b304620cdc6f8e0d6c5b910f3127dac0d6f9233c227683cdf40164e973ce9726802fb3c0a9721e14dab3b7356ca1e13a541da49f6350e88f1170ac6f925b9ab22071a8d7b5eb7ac5638113544b86681aaae77ee755581661d26406b6d8ad1e6799e2d46db5809e171c60b9bf21984fd9d0638e8607ac4e4316abf3f55a309c8d783b0f0d9ab524e42724ad59b0f0df7ca25d4d091e85e242cae914fbca8cea3c16e4b6d27683c5731527fd06053cc89ad644cf28182ffb8bb886ebc4a4a52523d7611dd19986edace14917a24a1cd6dd866d68e7a80c8fba05df13015e716a419fa98d0e93d2f25c2c657e60b4356cb04f5c4db23af20d36ac29ac04e5b9587d86f86a769c80d61cb1febe810a49250817d7f8d39ccaf131538b32d33472a323d4cf7d3f1988b28518a14d1198fcbe846c322d7d25e79e92fad130d8833956c1610577feea086836a9cc5274a04bb8f6d2dbc774814b928671c7f21d951248a9b84fe38e6059864685ede7879ede85898668c1eddd347263108c64e2cbbb7823aa4977c97c22110fa4fba495704b0b91ad1faac355f8b589d0d2172dad3451378307b228b2d6d3a062d0adf4f66c0366f2fb50b46194d11e0a7e07def81f941e22ca417697c53d64299426bca3e96e862aa3d691263f4bf19225af1551fc629290f156af56a8f0949463e13cde3ab08752d2b843571ecf20901ea78e9f893c91f971e578091043642f7f4b8cc74bfbd09b082c7e40476e5741f82ea76e2027e3a1fc967f4c2880450cbf9a4fe141a988d74c32f7ef4c32eb119581de594b808d9787a6c4074a69eef18a126c1f8d5fab1f83648518f8ec699da683740bb0596e658dc41c66c577a194e72985eea3663811361b5ac75b83076b8d6b61b22f83ec58e2225b6da44471a37c1fa56532e10dde529eec21d329a9722b5cf2c8e60e7067134f3ad449521f9db266a601959936e7e12a34a8eecdb8c4a05231db377152de66dae26809da16e40591d6d99c01e5279d4337dbecc2b9e4a78064d1fc95cee280051dcea4fe2c9fb640dcca8e2696471533b026dfacb97a2727328053393917a74d7c774a21756b9009d6ae8452ee396f3d401bd171323a2f600af3daede177510e0370ec0708aee87b7e1a0ab4679cd1e2ce798b54161f04ca9a719fe91897f98e595320fd08f1a83b93c48f2770563c42ffd2a28132ed9c939b74c81454be78065eaf687a211785bd5e98078c5dd89c1ae269964758391bba370218faee4b46b58b49dd7c6103de9704e4da82d9b415b2720e97a2abdccda307c120f8316ccef553eec5b1321d621846b84c8da3779d4ea183f6a5132295bf0615caedc4d7414a9ec9993795282eb23a596a1d609cf27393ce41ae15a6b124ef4a3a85b99da15c52f72489d7b0e6cacc283050cd4d9c37ae1b78afc2c40d1f8b02343f51ed859ff0648433d332f3084983fe6b618405ff265ea57a64ffa0218687522a8526dfb337ed9285512b8163b358577c3108c3eea1acdc69cb3183e3d910bf4226f1f06334c701710e7d745dba2ebe708e80e658b1d1f9ca417a094e7e2e3469e78b54db01358f1ac80db2ad1e79df5d18296a833055a5062ebee7d0abb59105c5bda3a089add50bf62818a7097f3b73fa43946051be7617aa6d2803fc014b655e86e6721973581aa73f395606b3a61388903baa5867d7ebe61a55dc0911b7cc11d8a3874b87146e20cfb61748590a7f3a9995cfe509a12e9b616096745bc6d8f68b9a41a1b751f661e03439db9c2c07866f8a8911bbd45e163cf1a1e8af76224ffffffffffffffffffffffffffe,0x4f02dd53042c6672f7cd512fc3561fa4559f7a7331a10655da0792c3f48ab3ef4e663420cabb40f227816ea9821633397be6a897e1a)
def b109 : Bank := (109,0xaf2090ec5b647f89b68dc2413d5a4035de6c61ecf3786367bac02525f3928668dd8486ec5985273e96ec5d2ca2c90a7e50934534ba377d8494f36c8e0e1c1c4db3ca486fa2d66bd6e401b9d80276bd66b452a7ad86783035b6b0307986d795792caa01e47cf5af3e278055349cb86af766202c9e4d0119bbd5875ac939f403395b9da9cc02f9c9352b35c19153f297a53f2a260eb350c13df8f432c681634c2f1fbc833f4eaec883284f3c853044dd5cbe261e2cbbb10f70ef08ddd3478640bdc01b5cf6468589bceb600ef47b59c065c69949929963a6039adf21d299b2e5fc210fe9d36652e122bc1625b4cadcf3b532da4683d428b933e2586af33d58691f3274517b403a431a7da5be58c25c02deb7f48188bc5c0dec0e8f44604bfb8a4be711363356acc6c88e7d251c90be223bf3a54a973f7111f4249b8b144525b9f66f9da4a228d1d8e091f0ad53dd212ef2ad43e241dc95dcd729f8200041f94eb3ba93c3331fb2d434a854b0ad37e3330e6ccb544f142bc3d428f22ad3367de9644dc46998066588ec89a5efe9103b38eea7a05e5771cdc08973a0cb462bbd0f03c2f7518b4c17772e93eb131aa00558c8d7c974ec8f57dc39740c4c8c0ba70efabc42a7b09c19cbaa655d398390de54f2c5f8c6742c8484d0b98c7e8d3ec74a3444753d3cbcae222c52e377ec361e9a1330c332165e1b0dfa71be3141631ec9378c6828c7d8ee2be9e10a6d06fd82d9421e5f519b9e324bd2d54422ab4bd24c79d8384e5864d5df927eeac9869c8705317d0d9a4ed50ab7259b0be8ca1ad1f6af03c488448f03d5be2d66cc725bbf089c183910fdda4e3347d17ad0193e46189f2602d7a2f98aa0f1b36945af5a296cd8f0551fc588bbcd2ec0300dd2cf74468f81ca069d6d572bd4eab6b9605383820949f83baf52bd7707e4a4107dab3aa7d4087198e102be55cd5b0e2e4ee53865d32e98729dc9d1c1ff185664f452424a2f266a18ff8951e3bdc4b02bf50348ef71e2a43ac128a67d5e56a7abe6514835c10fd535b936907825b276b2afc203a7a857039e9bd979c0ea15e5c04af0aeb8d06cbf4d82c75d43d48262553cb0fdb294dbf0d3caa4640cc6d1dae9943cf0a65d6e2d8cc026d5978aa0bcdb3d0551e9ab6433f78e004ed2a2d152dc801c7bf39454a30efdb81f81dbf70c52a29068cb217ea29dcee515fa134c58759665a5ca02f24f4053a5a669afaf9a57839a8c408c56707a967d600d59b3c1accf6f33583cd9ab00e287c1a920df7b7bec12560f8519240bfb8c6b61e786d631dfd024847b27a36e6c152a0d9db17937886e12f471df2c06034fb8e2f487607ab2576b8da20116c75ba93578693b7c886d238e71c4b6113edc9452e60d1d9f08edc43e6e2c19d298ec1952fa0b6e076d05f4a98371f13662443bc5a7968f708919b23e4ea6769078d742eb1e096e65724a500ef1f37459e68bb3e3dc029442f6da21433ba65dcc2845b6f42eaa036d4c19e9fe5e60cadb01558cf7be48a03d1248bc05127def3308368533b38bbf747373285b043f48e347ada90606095b5e2c712fd11ad66445b64fc9b68899ad622f9f551ac80be24247d01358aaf9f9fd4b1b420517fa2810b634afe649adce43e951c638a97c273b5923915c45c76087ff841b8e88ea2772338691f7874242e1ef8961cc4f7214350a57567f9aba942b0a13bb1a6422a3d3fe07fcbc5442658d3ca76292a2665fe99915251b94f18c922e5fea6a425657fa7449318c3c13895a8cef3dcc56a4720f0d922e7f1e51cc060338a78fe7449c1bd18f825e9b8765e907c62f608f3fa1bca648624612653d85fcf0ed81cec0d413edf20ac0dce06ddfb19ba0a14796669e28505d98df0ebaec0e558cb4b4c6a9c0dd75c0748acba1dd8a6651bb85d3512e381e6a16deed0c0c2ddeda159e062585dbf45563060c6aa2fdba1a4dc66203ec1a9fb7e560df01198e9410c45efe1cc7e3387f7a23082b30d1d7b50e2992651c2b7ae2c33e8b881ed38ac696351cb7811d17c6e37c44d761631a1bac88fb1d892270da509df65a6fb90a5b0e44bffffffffffffffffffffffffffe,0x456ce3058bd27fe4bd1a0c736a25d498e7d3a16c00da172f9c64ae915b38c162f49ff92f46831cda89752639f4e85b003685cbe7192ba)
def b113 : Bank := (113,0x62eda874ad2ce01cd2d4b856dd19f1458d701b9a8bd159d80eb1a28fecad64c2cb80fad7c074d0c9ad4d816a4f659e6609f906679a6f25683ecb2348e1adca494ed61c4b134de443ea45b0c5afe7f5a30da257c221c9576fb12ac28050d5237dbaa4e7dc0cca4f8b4456a22d1f253303bf31e063bb32d45868ad3377181e33ac22d5a4e126fe7f648725ab443536827c6ae7d9100226f9d58f905b767ae4513e30f204f0c7c8a275e6cc6a5c684c0ffc30ffc0c858e958d9d07ae4d29919c398994b275e0b9e8bdb598e410752b8209c66b6f45ea0c51b0e1fe5a65a7f870d8a3057f5e6bc00b3b1601a373400f59ebe7ed0251d60c7724ee306b8a40b7ee172c6dc62bec210df518ed8d3a19d670eda62d12e0748b465b70e6b81d4edc6f341d8306e0b3d8edcae06435810ddb9d55aab9dbb081ac26dfba9238d81c29e50e06c712577e8eae89f713842cf3421c8ef91757069143e76aac897a44d55b9f0a259c82d63662f378241ecf466c6b413df0b41832fd473338afd3060b43e817241b3371c5f6fa38eccd824e83b926e3e6122b8b4751219f1d927650be3cc042b7e667ed42033c7d0ad967da015e8b8330745ea016f9a6f7656023c94bb861dd293c406a6ef16697e42c2ea73395d0d09fa59a27f2d44d863222ff444c61b22b4fe33097855be44c7f8c89f6a87a43312d81dca21e0f6f6f078453b81b4b4983c27aade714a39ed5790f064a1f79e8a13ec42664237c85179ef814ba8ea5bf70621183bf695c574a1bbe8b09344ed30cb722c90d17dd874139e1594b93b7274a6a1e720b9931c49faf0a9d42b950f5f9238c906258a9d95fcd926cfea6e546918051c482cbfd2b666d4bfd341238a3cd33bd287462b03518b852f732ce11115e9eb197ea57e98d797a88880f2e7bf2426d06182d9093f79d3c14d2fd13d0eac6063570bc8bf4b280bf595fc334423108b30fea6bf41afc2bc7283a4c42325c14e3d43f5c7e30564b92f91227d2749a831f8e50beeeb150b4c032d0a8d777d0a7d728716c0497733ba480da3853afc408f458fb6eb18d76df1a2f102324c7c1b90875bbf76b842760f8c912f4e025f19d26964b98fa4072f4bb678a83bb84a07814877705479b7a62d2cefc4c3e007c323f734b46510794977d198d3f2c662fba4a7821ccac5594593e1687c9a29aa3533bd86f179524843cf08492a7a3d86fa713d7f05d41224482ba0febc8e5c1cd1b84d75532d32abac8762ce0f19a21eaee05bc03da0775784598fe759207d54a0dcec14aaf8126b9e7d816a2a1e376c36ec78545681be2b4e60f0b9fa24c917e743c19cb5157995e3e4f700000ef27c7a99ea870d82542734f3ff3cb390a906c39a0ecda53ef434182c2f7ca5b37051195d4c1c8fb35eb37c4e0caea620d7f3e42810e62f467081427cfeb3e300cf4d59dc2cd0ee6acbcc031e0acdb9908f8d73ceb1f1099db35005aa19ed2e8bae1d745d2de615681601b7ae7216d1f8b684e75ed80683f413048dde5ab569eec48320bf1b948a29c535ec7e37aca3945129d09c2d933fa8c5d2e8c57f326d0e405ecd25629d1e59a78b946a4b37a0d43f0cf96b091322435a7cc3f0ad89df64aa6b680c3016d65526fb91c048bab369623fff11a5b3574480e0179b854db5ab6d5adb2a1d9e804bdc9cd8531c3448b0e3286ce4ef5ed4b3ac8e48c4bd23127135cd2b7262fac1372a91ad62553b20d7d19672623e4f8a2e2947451f27c464e79bc1b886a8197ffa605584760f6623a74291cdaebc3d75b38942e5c4303afd4e107669259b821cafd703797745ec412ca56a5348237a2ee9c2ce33eac445e5b69e888d5f31cd02997ed0db86313c8c61db0b7e99420d8473aa6e6a73959d9573886c1697991710b8756f6ae1d08e899e94791ca0a169fbe01f7e5a1414e27996460957c8b61ff86d13ea906269eb73f18c12a036db01520c63f3b5e9c6121b227769f96ee44d8486397a48c195c1fc2f7bd0fe0ea60c4964a41537db63866661c6dbeca8252e85915347bdd09e42ef78b2a26859c10ab3c6f894f0f291f63cd5083b0e5ce42a26d39ce72d91509ce9c3eaa8490b359b3c3cd9acd0921557dc74f13fa0429ad650817f23cb8e9b5f80cdbaa34a052c55db301fad8c598df86e601acd6019d87ec668dca2239de3cf489912f3c7b9c44531963acd6b40574cba80b5acd71a662ae743a42a796969e5425c2e7547fffffffffffffffffffffffffffe,0xd3af44d71090f99f0908eb22f5cb69d7a26b88487ccf848475917ae5b4ebd135c4243e67c2423ac8bd72da75e89ae2121f33e1211d645eb96)
def b127 : Bank := (127,0x68fba02570666f969f6660ea405df1611f414a1b0c9673fff39a4c3614a0be22c805b2f5397a85e7a15e9caf4da01358d3ab7d3d3800b8cc740072f2fb572c46d1b0cb1bb3aad402b55cdd8d30d8b6631e14de495496e6d9da4aa49eca1e31fd4690be89948e8db17129917d0962bfbabd7b0a3186c03cf00d8631437af574912bc8b9ede64a2945267b79d13d4891322b6bb8d1d40bccf40ae2c775b5132e3450c2dff527c11883e4affb430a2c63bc90222ed96b1dcee35a6dd11024f7305a1556369bc91bfd893d96c6aa85a09fc8e0254875da6ccd96eb84a901c4fedb880a348eeb6ab3cd56d7712c5011da685b8d44451fd32fd32fe2888ac768581f5d25183d13c65fa63c8bc18a4baf81198366f5e04975d2eba481ebd9b06621b6357e420713a8ff15c8e0427eac6d8059ce2736a1e3b685b71e15b391ce68379d08a694d5330dfb0ccab296510b9e844de718cd2f07ae1d783d2cc639ec881f9c3473640ab30ff0cd5026ce2c39f9ca5a9f60932735c30eb393241be5694f081e70ecbc86d5b9dab613d370e78108452fed823f21c5d2e8e13f106dfd28823bf438c249874fc3f2e192431c2fdc5df466a530c8397532ba704c329598bef43b6b9313be47030c0e27dc8c9d6dc2e6d0c37a8b8c48bbf7448c7457b0c2d9256edb83ce2151399c8a8473c1db76a46fc44579b54f02c48d03cab67a888fd8c659efc0e15525696a4aa8703f79a6361ebbb4d815da18a14616ea06cb775e10602b747d4d33f1998fccb2be2ed406032426193d6b8b3f87f3475af26190930d16c429795ec81dfb8137a9e942368b08d3ba63af465360c1b298bd719772c40ef23e2246b554d3cb2aad62447c4f7192f8c04673e476d4adb89f39880c7d270c331d17c2f70ad9b50ef43e8b8cc308948674eb0f1eea4c95de3c35cb984a42ac21ec4432a7f7c3efe54c223784355d0944aec21c8bbefdf744e10dd48a42c3773d5704ee3c090903c7720eabceec61648c749d4bf951e2a7f4ae4b8c49a1e1d6dcf5d406c8a81513602baf3b6b862f6f52c9a20e2cacd4d1c1164d2bdbd3f355973030dca9a05953b0c0ce9aacf913d40cd8feb194e1ca635fc6cc0af2200f326abd1aceab81d57358bd564cf01ea2c5920ee6c678b4798d9dc1268d15c12ca8bd6adcdcb801d3b3b56bd153486a839183e5ed23d52af12de9f0627055f9c0f0e94d9965518aa699b2970f039f97df0ca7e22a41932609511f94c3efa7c066c35d5b06e7492e760dabac36603f2116e0a326f437f3fb0bd93141da213eb70ee93aace10518a087355c9770ed7e5b72328a33a3e4309f173145313b69ca44e8cb6da82b99f99d415b6d3172251c76b50f628991cb34e26451bc2b5b8e33e9541595f2c5c243a34fa9a82a97cdbcc2936fea5330303033295fdb250cf459ba79ab7209a196985904ed59e5d9a68329bc35c117eea15dfa20eb0f65305f8838fcab69211ae7588496d53f1c11fa8d7c4fe490cea50295cc249fc8fac54aed2ccc9f1ca9680169538f93334b7516760e37912e97e001fa5d227b1c1b9a2c9c1285fa2ef48db12f745fa148393432b63e20d3414ff33fca0b2c11f1b5303524eb62511f5f294faf88a46d724ac0c5d26d14fccf2912253ccfca2d92e8c1a2e79dd83e29291894947c1bb9e7459af1672b4c4fd5060182afc8cb539a3d40546ec7c34e7233fcc4e72c3e3762a062d025cfba3ab382d07357177ce902d1ee73815968ad61d24b86b5169a81ce7608b3cbd0fe049da796e481fc2f4f3443b89d49e073c35950a9ac3ce0792b91d9796dd6286d7069122583ad851aeda7a0c3b4450cdf7e90db097efb30a22dc31edf05e4a1899a5986696646149e83edc00d669736173eccf337ce86ce966b0068282dbbc3e611f2d3e219f0f76d0505f2f58768536a038bd1c056ca16e1af4e0b89af156bd8368785b06f5aa3d64740cccd50b8653d44bfd22bca61d0ab333730ab90813c7bf15ea3f78f204275433cef0d0c6ac320bb7edd04c35630b0f73af55a5e236405c3cf0e809b11e96abd7ab1b9053ad07b61986de0b5ca09d8d5fd84fd11489f3c62118f3e44a22fc86f335c82e106758dbdbdb1ae6087413acdd06e33c6e1d7960841a7ae1d8f31d82f863ea2eb11a1897fe918588d7457c61e81378b0539fe26ccd91fe728347b2053a34bf7da194600bd0062985befd2c5c6a3888f78560bf34b3f41a87bc447158e9150f4f2816d9b9d9b6814f2f0a8976f8d25273b9224f40bc9127739292c7dc7b9b406ab858b5c3ad1a1d5602d9de223a312e55d6fbc0840f7daea9d231710f5d47026df9418d0b1829fb640e2baf7c9c0bbb3f84ab080435487f37740e4fc9ac81ae0147f7799eefe280758135921abf1dfc429709601a43a508fee3f563a338a902f6b64c6f6326d6f40951cc5fa7cfd805928529cce528526806fcf97de008d891d3ee79a59e77cb891b1007bd377b21e944c39078270c8a5e137bb2fa863df2b1d0f0990990f0b8d4fbc6159bb54ecc510c7da1216f8c228cdcab76f5826e4939c1b8b5ad1d839c927641ae4e015bc593fa6b484b597f268f6a01cb72585c6e206c73cf3ce3604763a1a4e9e44f29ef412299ad665120bde53c89ed29c14aeecf4907a5e092f377528394be9ed908702d1fcc48cfe2d038426de5c7b07e2c9e3211ab6d5884c79347e0de174780eb5fec2424c9090dfeb5c078ba30aa27db2d6e8c07e03176b4dbe4550d92e4d1d9c5352a1fe152b28e6e2c9d24683fb21cc9d5198f198ab93384dfc1667adb3d0e22e5e01201e9d11c2f36d79fffffffffffffffffffffffffffffffe,0xd1abecc77cd2d01d1fd2d3047320a9d1a357d98ef9a5a03a3fa5a608e64153a0b9504ce20cb4bf8b80b4b3ee337d58b172a099c419697f17016967dc66fab16)
def b131 : Bank := (131,0xafa8858cd3b40c7e7e302dcb31a115f5094777a3693e70454a8839f25b17bb8a4eb872c8579b89d49092b91d9ea134e1d63bbd5b1018a6f09e1e43d9460236af770761c508f6c1d55b5adaab836f10a386e18f52457f2989361b61b24653fa892bc6c85267c6f4c67b06960de632f63e64a1226312153f1fec259e690dfe3f2a1231933ae0b2dca9893e98197c91953b4d075c92879b3a8e283e4f4bc9f051c57367852dba4c395161f11db0db88f868a9c325da593588fc316b286edd8535a30fc46b268345eb64b5aaed841821b755ad26d7a2c1288b35b320ac3fecdff0d41336b34452db885d1a0de6c4bc93d2367b058ba11da0fe5c57b9b4d81a001606cb677a8e9fc0411eabb4aeda90799e095b752dd57882766278504eb469c7b78e58b5c8287919bd0fb31953187ae0d9b075e18ca98cdf0b8de788dc8ec01a3def1600dc4ec479ec49f68b1715e70eb0180d70e7a8e8d16f916ab288e0197e7cc78cf9fa601c45355af2ece5238cb05e919897a0d31c4a7374f9e05f392490b19d7fae634249273e81e70a9262495ff2b9b81d9d4ffa924649509c7375286f13049afd648323d852bb38ef61e27eca3ac423909c4235c537e4786e63804e3ad2d5e0dbf6c1ead2d71c807180f1dace50946aee997756290a735b8f0744d850f684133bdfef732085bc286c8bd68f8bb13500df7090efb00ac8dd1f16ba4b60d038eabb12ffd23755c702c1b497fd15384ee8d6981818196b17721ca8bf9482d8833bf970d9ce6c3a7f73046d04a3e6d753d134439096909c22c8bcaeb67c43d33fa0934396761b9a70b2417f32f0807f9f70d6468d0d24b0b1626b0ef9fe06db10d3c224dee878785dec910f2c236d1ca91ef7151fc89060913f8a8ef78953832ec21fe9458d4ec0dcac68a5fe10dd33c0c7d34444e2a5dffba5472222cbe30387b491a24cc573ef03df3a8cc91624b78c4c806e5fe0aade8f17b5507fa76013224f3db8494abd06cc0cd82f54a4876f3c825af1ea2cfd13186618c8bf34578f5a41daab92ad2f906720139827d2d527556e0c703fb0e5dc145b6da283ba70dfc0e319bcb059968ca757807ab94c5a66834f64520da36b81bf7616686efd81d6c5b04a0105fb139375cc3e31f0cebb27237e820f5a1f0a640c77e2a6547ee302650f85af814c06df3b672699e65939b73ed80ca042b2dc9c8ac35d98e719bac351393b4d413310e4fcf748a9c48e544bbcfc9c2332e7ad334aed15043666c20a8b752ccb5e638eeae8478d914d2d2ca26c7885d5dc7316d1a9102bfb7907e09edfd408958b68f509bf78e6549144cc8a24a99c7bf642b13b16112eb8c19def7b9831d748868dc865bf2180e7c6adb0036d58f9c0613f69883dee4de1127839669c1e4887b277bc1031b42e9d40b70fdb6fc3b40ae5d0b63019989a75f0681b976e9d8160fae591998005df411f2933de5e9ef3253e20bee80059825179f7478a27e451e2ef9e8a419a0df8cb65c02e6ba8485759d00e9b4c7eccf2fc459652b70469620ed4a69a23f4f386a840d7339b7b6619b7b6733ac0855870175027afce565ac35a6a73f5e40ae80f466534db963c06ab5580f1a76cb2998be10217bacb721adf0fb584ed35de84087dbe16a49f42398a92546710be495a1f6facce255fbd0360a18506c0bdfaa47335f060aee6d527e959026a5f92ad9dd418335360ba333e94c86f613297ccc5d06cac6ca157b63e852c4e1c8d285f1b7aa14dbc14334b0543cf3fa5fcf3c2a0d2cc28389eaafd32e5298f0003c6529d32fd55e4d52bbe068ba5b9850a19da5d1607dd4abe2f95cb54042dbd0c2f6d080ab4ea7d1c5627873db960bc64263d069dbce1e46a1e4dc14847ee12d74bad21df884a0ec9eeadb59887c34e914628972c3e119adb579055e73a11e86fc8c4fd85e21739ea82460f4b1301ac74ffa5ff2e3580c8d2f0675cc5d27c98f8414cca087c64f92e8cebfaf39326a03ab48a6512d5c0564c9cf5fb16c6ef0eea60f4000bc195dc3dd8da37a5be238839389367e6c91c9c11c47da59140cfb4079737e2b51fb3a780b7cc0a2f56ba139c63e9320904c97c639c85d6ae7c1973e9d04e30b52b431c82e5f3a60fb1ac5ace8c9ed81742e81b7931735a358fe4b3c75c0e874ac00d4b85c0eb8f349f1cee5d0de28885af0f5a11147b0ba7739eb76a0b17d8561861861a86fa3415bb5fd08b2dd1e775c4c00323aee78bb4d10be6246aa9e1fd96e8005da6fe1e5558919f9686ea2278af13264c8f51e44576169e42b392e325abae98c65d756931d273508f2604c2cbae6e94bd297675d3432064f1d1196c74cab85e17a1e8754cb8da622e0f4849f2b132baacf355d4c8d4f9212f1bd8b5871539246a9e5589272a386b46f74d7b7858a1485c67e63a12851a1edeb28dde205a47e1d518fc62ae1f896811eecf64610626296bbf59afdd69464608626e5c7a075090f77b4330b7bbc242b8178e82873cfbb1c07d415a82be038ddf3ce14123e6501b6cfa5c6858e97cdb60299f12cccd097741f450e3fc70a2f82ee90b333bca7c00ab2768d66d9ac5b935400f94f47107e8af7a4929aa5594925ef517e08e155a631cbd427e454a89f90af4e3196aa3782474194e36d736ceb6c72982e241ed823f6a76791c9704c83a4e279b95bf10714f578a7459a886e761159a2e51eaf2883f8de74195908d1fe2c426a60b9ec7f0fb2a64e05a59c2ec637439a5a072654dffb2b8f9683102559e6a902305a7c7537f1f1a5e520a65a89ff915a6504a7a58f897916d47998039eacd5e7006678ada27ae67d5bc54ac30146f6280c352a3dabe66645b8bfda1151c8e1c4e2a216ff47689b441567f2fa611257ea48865f4fe6a82295128606f26f3f1ab563f3d93d818522ad9108d656f65a7439c2e5a6f6a6b1089bee98653ca8d98a85e85466c54f29865df58e0e4075891dbf5afdb891ae027071a90523a68d39bbb857a8777672c5971282ffffffffffffffffffffffffffffffffe,0x4544e74f094265807f966f5bc3463757575763161ed7b34ff00d32148797391512eaec62c3daf669fe01a64290f2e722a222a273a784a132c03fcb37ade1a31baba)
def b137 : Bank := (137,0x62c7893fd9ac3a2a015170d66ff2478d19f468084d945e77517e8aee7a29b210162fe4da09c51d59cba5cce974e6ae28e416c981626523f40e32d7dfbeb4c702fc4a64683e72039da0fca591679a2694fc16e70139e4c30f3772f0a683ce73c1650f4eecf0c321c65c8305d5cd3b7123b72ceae8304e98e7f64273a2a1aa61670e686558545ce426ff31684f8f4977dc088440efba4bc7c85a33aa0f256eee120b96db69d0487776a4f05537097d8d722ac265a16990d513ac6fa43b74b8d36e20e97899a95991e970476cb1d2cc591df8c3c8776b400b5bb84f0c7ee268c1d3bfda43c19340b81d02c983c25bfdcb8e98f1506c7e131a74cb96321f8d82a3c65ea2ef238d2c4b81576ea81d234b1c4f74577d112f1c52a8cbc94a4f4c5528e3d222fbfcb9629e8ea2422b24d442457179469d3fe321ddb308fda59a0016696fc4336ee131fd69d0c288761fbe4027df86e11430b96bc9d7a33b797840b3484b34087a7b7317ae444f4e83462d487b5dbade12b462c172f22fc3f5e2c61427a8e805c5790a18d1ebf0f8e96a9409f49c56fc93f6a392f9029569706b3ca4e12e2ebd0a3142f5d1d21c94f359e951b939709a62ee187746590e9c9d8a971fa318fdcc2a292a5e9525150cefc6317e095a9e3b58e0ad88b9d11b5071adc795a93982d1acb777827307833907bbb4d62d0661308837ae7a86e9f18f97615e75ec110c8d966f508dd17861c3f0e187a2ec42bd9a697f4f240b0dc9f1099908f93b0d024f2feb3451a15237bdb51ccce2b6f7b12a1628b27f2ccc1e013ba1b2994d85dc80783334fecb2822bcae4df6c1ad60dbec9d4f5105349252114e8badfc8759ae13fb5d172884a4b49a95e531a2079f1ce3e78116329ea564bd603389a5ca9d4ec99372b953a591cc06bd4ad2ecb0167857c4c8fa879a034dd2d4af39b20bdc10c651f9f9f8a63083bd04d9ccf4ba9d9ce100be51ce29f4021ce6e574bc4b854324e64ef0f5bdaf0f726724c2a1d2365ef2d8e4bea3004c80315f49c6d3de9b073d82c315f362531f8ca46cfa8c341bce34f6b3f40a10ca66ecdd994c2140bf35bca31194b2756fc0557e7eaa03f6ae4d2988c17d4c4e48827d71eccde3af90449c8cafa1ccb1f094eb659f81081f9a6d7290f8d3380355f533ba468762cd1b85897732beab019f4f33550234cf09c390f32c40aaccf2f9c36ff235b175ac20c0c10d6ba36b13fdb08509b638bdbd560fa05f06abdbd1c6d90a0ff416659c54f9a20b41167ca8e699a0bfc540bd64191b6adf9999fb56d89826bd02a0e82977c1ee94719d2e638a5de0fba505c00fcc1537d74f106a95608f2ebeca833f031678ec134af96aec00dd5a7d4b20dc79a226275fabce08ad6d00b6b51073d5fae4641440f3722ef230e5ede9c313dd13b3c08a74cbc27d0b1902bed0b7d4098d0be43d32f18c8a16fe2c55f9448a7ea8d1fda144c6389e83fb6d89579c100839ea91b6dfc179125eb887f8786d898804646d8787f8475e973b233515e983529c6394ac197a8acc4dcfe741eaa56b0930c5b68c32435a955e0b9f97de5da3a4226198bd19864425c5ba7be9214a2cabee591f329e533e269df54d14a119d71ab21a477235891ac4ee2584d58eb9bd016ddfbc158288c78c4506a0f7eeda02fa4df3086b66ceab2424d57366d610cfb25019d520b6ce47f167f9a3f89cdb412ae601d7c9958470918df909fb1890e21a993ebbcb0c41025d17bb4efdcb77a2e90208c34fae868e37d391a27300ce4589cbec716175ceaae24527d693383f07325af92891d55c94072c29d379efa5204a5f79ecb9434e02be54c2a28b67c18adced460f9b45150ca9fe144e1ea57174d689916b2e8ea57872287c9c95567b99e5940e1c0a69e6779aaa4e49564fb8fee01e2b10908d478077f1df26a8f6be0d6329a50159b66a0296531ac1f5bde1e9563d577b109c003908deeabc6a978711f8d01d833a6fe552a9fd97306e02c7e2061db1f6405856f9d6b9f6a1a026f8db860fde24128ea54769b3365b8a95c52091efc2f426a848bf6b92d3cb49d6fd1215642f41113ea868558cd6cffcdacc6a85855f22266a63dee159223cc0f033c449a877bc656733cffa8c0a1d0d0e79c2c2e140c57fcf3238821e53667bd1e8e7178bde66ca78411c2036d6ec5b8f5464b3498abc768ddadb011572a5773bd604d81681b206bdceea54ea834d9175b695ea0c3870c15ea5b6ba26cb1991178e4c113d9fa7e5f9bc883271e8899024f164f99aba237ad7b1175667c9a3c90097bacf3312e4823af5c412748ccf35de90f91e023af30bf3254a933f433d7101e27c0bc43c50c8ef6659e79a66f7130a3c23d0c7712540be0e3f4d4cacbf1c1f40a923b8e16650dfa66b256a30c56a4d665fb0a66871a926e26678250afffd429079991d92563e963ab839fe0d4905a092b07f9c1d5c6972cd3d73b8024be8d122c5f4900773af2cd751acec85b58e1d06f60b871ada137358ac8c764b4501fe7346b58b39fe028b49b8c588ba695c0cf8c9f5a5af931f303a965d1130390f5d199036caffd4db02662ebc270369d7660d23427751f0f8aee42c4b066eb94ed98efc68391251a49629227058fdc66dda63b56546587f2585a1a4fe1a62a6adc652060af6156eee38b6db471dddaa1bd41810b8c4d1b2dd815bc4f23da81bb4d8b231d39f5581e16d825b89ce476906da1e06abe63770c2d7aa8903d3bdcbc09155eb430eec0862f8cad1c52aff807fd528e2d4c7d1847c14a0ed3016edacf9f35b7680cb705283c2dc27cfc146c694db6ca58d8a0fcf90ed02ac7d8382dfa3b025a40dc5fb41c1be354e87e39246d289c19dee60e452d89271f85e06be09a9a01cdfb1f8dfb380595907d607640243e7d6bbc25279290f75af9f09009bc276d62eb84ec00bbdd003721d746b6e43ef92b6016b8c89c67398e44c75a01b527dfb41bc16d53b8848f9f1211dcab683d82dcb7f46446d33810f6b5bc20732d8898bfb44a1363c9920f37d6c36becf04993c6c852f18be9ea1cb8b206b35813474e15e5f4638e5d5643fe186a291689456187fc26aba734a601ea396de365d02e9b1eda715e0194beaf9984325950ba5a5a5d0a9a4c2199f57d846349d58b0d98fedfc66c346ae4b18869a5b8198b6cab3b8e071dcd536d1981da58823b3f22cc69f6417a09be58cd13f37105dc41960dce456aafc3f556a273b069823b1a1ecda90f6768611e2185b9bc256cde1665dd69b41cbca875000ae153d382d96bba7fffffffffffffffffffffffffffffffffe,0xd3a7e4955e10c13b99dc83087aa927e5cb69d3f24aaf08609dccee41843d5493f2e5b4e9f9255784304ee67720c21eaa49f972da74fc92abc21827733b90610f5524fcb96)
def b139 : Bank := (139,0x1bf2a818705b9373bdcec9da0e18154fd809a33d33d3e7e00954aa401f9f2f32f3164f953127f6a03d06879e160bc056fe48ca9fa2f1fde193b28850ad4284537261efe3d147c5fe5461ae01968db1698075862a7fa3e1103acaedae994a0bff414a65d6dd4d70222b8940a1bbfb43cc1f833c2dfdd850291d42636485055baf0ff927fc3d76a82849b19332c4a27fad233a61a5865cc4b5fe45234c8463750ef59238a1fb7e147126bdc2bb188db22a48b0d1b8ac7f6fe351d8b0d12544da7f8466940cba5556739aaa974c0a59887fb06291e82ccf3d22fe7f44bcf334178946092ba2879dcca6569e01e5a994cee7851752c9db2ec7a966a3e006007c56695e374db93cc847701d5d97ca961a54fa6eae03b884cc43b6d11b6ae6a581e781a56756d88b6dc276e05b2c0399af2e7039d3d66700d3681dbfdaf548627a03a28e67145c05e4612af5bf8f562cd7d5046e2780791d882afacd1abc4d4df8cde2100e3d366cbc700847b31fb2b705d95674a4f2e31932631d3c94b9aa6e83f2af4fd8824887f1a058fe112411bf2f54fba9800dc670e4ded9e6dec9c398ec0065748c5109792f9fb46d42b62df9f49e908a311c677f86414944c7a7978c8a4a0987fb98ef6ca0451d4e649f6e076f92672b8a20536fb915a1ae408b3aaf3f3d5734409d616a2740f9d4cd83ae32e72184e74c75c1b32b9f01d68314b29771912efdd2263ba534a305ae3a299b63a170e4a1ef785270e85c6d9945c24beaf943ac8b9a233116744d70a7d5f4933699ad51c2ff6244242246ff438ab5996ce470eaf60d636c455b6a88db1ac1bd5c3891ef121caf5d59901d0b8099abaf53848f7863c13c26b1a125df73bee92163590f20f18b1afcae992519e0a5a50798a499753f58d058e6b65f70ed41a132160adc3be9b59c680ec1bee46c628d5b492dab14636277d83718bab40d95b90874f73bcb84276a6c0b5747404cf78c3add97168168e9bb5c31ef32028e8a9f5d48d248d7b037ac492c4aebe545c2d704fa8228f8de536ca7b1f14415f20eb5cfbe90b3306b291ca14e25358333425f7cc05b4f5230dde49ea3c57927bb0c4af2da003314acbd865f23db036f13e986f4d4a3302444178dfea11eeb0f0d778857fb1e822243f5f6232361ce992805265ce1b1311bebf36094c5c558ba06cffff3605d1aa3a329068129e203e99f6f5333332bdbe65f011e520c7e7ce3845aca56059a06a535a21c73e7e26aaf2130caf5ba0b1e34176bd4c3213d5580bba63eb3d0d4a1c5a3852b0bcd7c65dd071187914529b1cfd679afce36528a2786230ab9193e0ca5d76639c66eba5307c989d5010ee5ce264a1dc3d3f2f0ee14991ce9dc23df5434d8284dec0d99b037b2141b2c2afb835c9da498559d466fd98ae6a86496e4eb0dba2588af8356b18b9d18d6ac1f511a45dbc10547be1373c2dd332ed0f3b21f78a820f05258c6fd1c554be997d2aa38bf631a4a0f912c121bdd40eef1b63ddc0aef6120d227e3acb7e5ac5e100659a60087a35a7ed35c65a70c892bf35a2a373b1516b3f5244c3968d1aaa5bb86e16e51818a768761dda5558b14dcc19a5ff6142b902750a1bfe9660ceca119a7d147da182f2d6b4f4185be28be59882e8153cd36686a736db395859b2cf2a05d368d988bb59465f11a588fa629add119b1688baedc0f043b9a6b4b59677083c0edd744d122c9607e62fbef000f7df467e0693448a53e5e883bcda4f0a80543c96cf7045e9f2b1037a2e61b16ab37c3ecd568d86745ec08f4690a9962ef586c3b70d86bdd1a654258bcf7b8b25525d99428614299ba4aa4d1def3d7e533566e41027a925790209d9ab329fafe1647d52fc25361324c86ca43f4abe268796471cd5ec06a4bf2313f49580deace389a329bf2e45183965da05ba69c18a274fd94c40ff191e8e52513773bb22929c5e263fc0856272f1d1b592ee14287749ad8b8f4e46a08c0cbdeaa8ed78b601b47adc555ef4c0c4d4d6c56fb4e9b00c861300d972df6a36b2a3ce49ef57a1414d5212aca0a17abde49cf35245f8ad67e0b90c3c309d07e6b51fa24af74a7f30a1e0bcd1502a2cf41e1433f94bb04b8c952676f062fe97f460f6e64a931d21d20b1794b993e9718c63a5f2674a7a3412fadbe889c579c38a442251c39ea39117db5844f0178c2d9dfdd14a2efee6d0c7a03c88f8f4186dc02e665d969ba667403b6182f1e56391bfec1756583003069aba0dff6271ab51e36a4c7e3cc6483c12633c7e3256c78af910974a53c6e90fab57c25d8f294ba4227c66850f40979bbc96f693dd9e902f0a1663e5e6cbe2820ad17a1e17a2d41051f4d9e9cde6a7034cf131622ff4468c8f32c0e567b7726ae01867e691ae49d6259f98601d593bf568670f802be793198c9e7d401f0e616ae189e2c48e2bac7fa6197f8d751c48d1e460f0474532257adef8421f7b5ea44ca2e20f78b61c6a9b8a5fb2084137e9476558e1b47d8ed410969d2ac3776eec354b969082b71bb58be179757609630031a41baba7a1f46b7845dc619b1381f2bbdd4f81c8d9863ba21fd067f8d1cb37503102302bb34e2c7f982f35cb23b9df42b2102f4084d42fb9dc4d3ac56f3cbb820c2c6a5cce958d0c10774f3dabbc2571db5020c47cff3e23040adb8ea43def9d494e6178207b878778107a19ca4ae7ddb008d2dc5e55ed05fa0b7aa7a3b4b100dbed6b8999ec29c4d4120ac8e50de66475adcf12f228238aff18b66d18ff51c4144f48f1c7e32d193782aad2852d5507b262d31f8ee43e5bac5b730034f0f2c00ceda35da7c278035f87e64b43e72a1539f0b499f87eb00476d83b10b1c4d25ddbba4b238d08dc1b6e1f13964ab4bf88d5400aac47f4b549a723e3d2be472e8a78c0c2f43031e5174e27d4bdbdb9c6025a13a6f24c93d972169018e76f42d81b2767308f6f2a54f6f10ce6e4d81b402d23aff81b62e3217a131d1b607fd712d037b412a1906bcf22f6f44f3d60985482dedb7b8132587b45a9d122e568b786932077b4261f3b0a44296dd77eebb6942250dcf8640750ab8bf389ba7248493976473f47542b8ec2687529bd50749cf392e0abd94ae164362c184df4ecd5c398ad4670eacdcbec860d3194e1f64aad80cd1ff8b301b5526f87298970134f2afc87313a79723384fd53cb203acb5eb1d070887ea279e457e110e0b8d7ad2614d187079beee605e819ddf6783862ca1b1cf8d413360bb4b65a6d2dd06cc82b1f38f3e2f6d13889826b1ce3590644722dbd1f3dc1c87b5dc364a09b9d90526c3bade1383bcb2370256ce7d1e22d11e2f9cda903b134ccf2129f5b07033a799e5cc0e0daf9484f3114e52997502cfd8cfcc6fcd02ba6529ca2ffffffffffffffffffffffffffffffffffe,0x6156ee618321497c15f05b5ecf9e62255e53d52233cf9bd6d07d41f494260c33bb54327aa44679f37ada0fa83e9284c186776a8630ab7730c190a4be0af82daf67cf3112af2)
def b149 : Bank := (149,0x1b789d5bac8b43d8252906f0b44d76ae47b61a23477143a4f59986dfb6199af25c28ee2c4537958459b7cd2f8613032187d2cfb66886a7b0896517cae159b3474e72e2cd9a8753e8a6913d9ca030a45ae68fa8edc57c59d68943014e6f8c0057334bdd5bc5d30cba3dabbd2ccea0031cb11ea62d3f5145b62491b68a2bf2d195e234fb29a14e0f4f62ec21db843746f2f0728594dcb044cf63f5849c4eb8c75c8e486bf1bcc8835f704e9bdc10682c37af5ec3416083bd9720ef2a9ec6aef56344806bcf58048b1abdd58de5505b5c13942ba31cb4fbdf2d38c5d429c83ada0c5151fedc18db394d806ca736c60edfe2a28c26fc3a3b23a46b02b79ed40d625c4dc5c3f6418ad439e43bc9d1f3484b3e2e4f709e70ad460b832e526c2cf5e3315a8cc7af34364a74c1d32b69eae3c9003de914ca25ef0024f1d5e5b53abe42e03d4d094f8ed9b71f290b2bc07427d507bee5b80c1d113ba649977222e0c0769df7877b4372ee022d2a6698196654b440774ec2defb47bec4518bdec50340b028def46288df78b61107d9969fe1a44a9f0f9522587f9699be088e90b045e8e6bddba5484a976ef59c5e88342592962a202ecf636b6e9976d6c6f3740454694b667a930c87f815f16805a3ea07f84c325799be839b165a2a4b32b68f16d4cd2545a68d9c17c3e7f4a4f70d8c85c8304e84c6c3bc94bf9f0986529a3dc4c948cfba5df3129323bc594a61bde14365152a86671bd2f63998552a29b0a1efce16ecb7877140305d6ba0c028ee1ed376873d6aba63328123e8fe8305fc5f12053319755af7b419079a8c4b7a837ec15ed23159e0982dece6c1fff0914342b923312750b0a243ffe0d9de99331d72d1dc0a7d090be503b8b4eb8cc9973ad0396e8f5f30d41c00e0ac33ebc5da702d7647a23a185ad71c07ddbbe038eb5a185c45e27c8b5444df7cd42cb0a1434d0acfbec88ab44fb105b4f2229337ad3b9dcb5ecc9444f2da08d30f59c035236df623532b11bedb12b00e6bc37dcfe2843d9059f456006a2f9a09bc2147f3bcb86c7a8d237734b4e121cb4b3bb12c578d8743f9c440fa52ab90b5b0dad09d54a5f02239fce303b7af08e5f28e913225c53e9c43d7b70318ee66954521c4cf47d99be2f32384a2a9667707f5585ef90e3105243f0928231c27de86abf9f0cf6690419cbf168c93168fd39820966f30fcca115b545c3ec70de49ec38df0e8ab6a214ce8ef966dc2a43d0ce8991730bc2543b669f714b0302792cb9acef742d0bbdcd674d27903035ca8a404bfe07967e359ac7e69e07fd20251533c67217749441d62abff551ae08a4bba1398f0529b0993a1f7de53d00bca7bef85c990d94a0bdda2f495433a3e6012019f1730aa4bd16ef5aa67e6c90c268f11f909f88f164309367e655dfe46c6a59172a3a3186317153a26958d89fe8ba79dd403d9a171cb81d38e859bc02bb9e5d08354fd527ed029b3961a736502df92afcab047f71aad23ccc1866b060d6618333c4b558efe00cd724e3d475e5d6a315ae9eb8af1c93acc00348e4fb908fc35eb2a54d7ac3f109df2712c039829ab65f886ee0d52ac1dd847e9b5650671bc996f83b2fbe242880114247df4dc1f6993d18aa2f2dd48ef61c233310e1bdc4aed3d15466335283c1bf26e92d9429b49764fd83c14acc7af92af71324a0c1ccbf4ce0c149323bd527d6060c17abe6bc8cd77861eeb313d67d5e8306026375e0eaf5a39618078061a716bd5c1ebb1970cc5966bdee45405d24ba02a277bd669a330f2e9c606a601cecb73b373b4dce0195818e5d3b9432c3caea3c376c26436ec3c5753c34c29d27abe86568e469d92387126e589c5a985f5791b39fd0ea93708037c663ec010ec9570bf9cd8ce19ac8c3f02556d72d3adaa903f0c4d661cd8ae91cdedd036ba55801aa5d6c0bb7b389751037b25ea5eca99c1457a8a0e654de95e937b0083d67f6f491c5ca805a0153a3892f6fe6bc13e52f24139f4cc0bb85e87740ccbe72093d29e2e45129076e38ebb9e979dd71c76e0948a2740d10f6365aee2231c7ff8e3111dd69b1bc22c14f59e4a1cdc33d958001a9bcc3b385279af2b0ab604a31b759d91b3f3626e6bb631481b543a6a73d84f9080a6de36c7b650109f21bce565caaf9bc1e23628d252fd292c51b11e0f67d5494db015cd5e7a9ab303c0cd595e7ab3a80db28ed4660a3a663f1e02f3d01e3f199714198addcba496762563d406b4f2d602bc6a46e6925d3c044f1b73a5d31f81bb7607e32e973b63c88082ea488d7470da45baff5da25b0e2eb1125743fa18d49491d22b4f973a7cb512e24a4ac617e65b14d880162fee795fa9e77f468011b28da61138d317e4d2af7f090243fbd52c9fa32c72216498867a29a9bf6687e166fd95945e611926812dde327821f42ea3edf15d0be107931eed202b44e925677f6e86039c06176fee6a49722d411b96805cd6d88e2d77bad1c46dace805a762649b8e789b381a2a93dbc954581cd91e71d9276b6031d6f8dfd02a19261502fec7dae301b5a1a93bfa21627ba89c39c3915de46845fdc95822b831a0cb2bf517f3873fa2bf534c16307511163c95eec98502fae8175f40a19377a93c68b33df3e1a52a459466a1598a68952961f3ef32123b62ff24119d47c70e3e2b98824ff46dc48c3c0c89d08fb5cf6a63195bceb7c42e44c0f0fd18a3d8d3c2cd24d9819b24b343cb1bc518bf59f54bd2239358a075eb8146b27112f4abe6a49cb5e5761f702598c6319a40ef86ea7ad39224696d9863153e905f7be825f2a31866da58970075e9d571a469a55bdaa596258eab97ae00c4ba563cdfba08e323333131c4177ecf1a97480b84afc59cac7d5d04920babe3539a3f521d0fccbe97089caa6e124b4921d954e443a5f4cf8da8fac691873097c742e3e90ce189635f15b356261edf74314d081bf6042ca30bbede191abc0b5c8a3e92b27cea909573e4d497c513ad03c01f456c50dab277bb4b77b9356c28da8be009dbf681b82d3c1323318cc4c83cb41d816fdbb8fc05dc08635e2d5b6db6ad1eb1840ee80fc657929e0c60df1e251af58a478fb06307949ead8280f2a73ad40ed99fe66dc0ad73953c0506f63f204795143347f2a54fe2cc28a9e204fc6f5805b4366091dfd5e1e1eafee2419b0b6806be67a554cc4b37c61a9095863ecd2332aa5e673847c6808e4ca4b73fcff3b494c9c4058f88771166eef463ea525844221a4a57c62f776688fd6e40bba0858a79c3e1f0e794684177409daf90e1786d93541b9fbc03df9d82ac9b61e870934de9d3e43c543d88285046f0a8f09f2e5ecb7e7d14c8af2c82578599a1ea4134f51328be7cf48e85daeae5611164c9a221a9d5d6e85c4bdb2ea710659ef87225294a44e1f79a608e574de3a0d947c72857a9337b3257a8538f8a6c1718f434d2a3755df508c18310afbaaec54b2c2f3c29bab98ec1b94815d2ea04a760dc6757650ff2888973976c1d3391f89ccb836e9ce91114f0d6ac98fbd8478327c84f9307886f7c64d5ac1d127ae1c9407e6f433cc2f67e0293875e48b8b6e63842e15b4326fad7d930b6a1d08719db42c39592c4f81d41cfdfbf382b81f2349a9c341e2d7e5aaa8902f6724939bd02455569fad1e054ed1088f41b4fec8ff137f2d82f1108b72a3705129b1b6f1e41f1cce3e09e3db63652283a20c548b8ccffd0b361f86cd0bff331d12a304ce1f916d399b0c0a15fea140c36672da27e1cf2e2ff1012b53a2788e711e45cad4808ff474f37f5c7104f86a528a1e14529587c8238ebfb3dd61c315f9a4dc892b0d4913b259fa8c386bb20366e6195b96daa2cfcd156da76a619d9b0117240e71b30189a5bfdbfda59180cd8e7024ebffffffffffffffffffffffffffffffffffffe,0x617e4a2145b173f4c76e32fce8da284527e864f40daef5d2746059c48e6818b92ebdd6c0bc985f9288516c5cfd31db8cbf3a368a1149fa193d036bbd749d181671239a062e4baf75b02f2)
def b151 : Bank := (151,0x4199f159dd6e340e83fc1702c76bb9a8f998211d3f3ea56e04936423f109b2481da95f3f2e224722c60497cb73de9a597bced3e9206344e25ae0072f055ca46f2dcfced3d894ea83d3801d47fee83149ace588cc30c3311a735928c177fe06d5d1038adc127e877fb85f920ed47022ead8ff4e899a5b05861730db0ce861a0da599172ffb81d125f7875c6411bcf62098eb87be922e07417984868df8d69372cf34ec96b1fb161219e81092ed36a4e0d7317d61afa33ac1c95b2dd2422b12e649624147bfd5a5abfde28246926748d432c27e9ab1e8f20ae9865d413c5e3565f90d330519aba7d8917a906f6f6095e891be5d598a0e7537f9234c5cc29c4c0c8e50ce8cb127fb2b9dfa1d611f0777610916689086eee0f886b85fbec7e2882bda475883b337046b896f50451f8dc9f33e59c1cde56b2006004d6a7b3839a7ccf9118816c7d0fa69c0d7defac0e597c2f8da04622ae99049a87d8dc613ffc863b1be15920997540f55f5b53029c2e4b279349d0e5032b6beabc05272dc2f8a6622d51ef78ab446651f43b4e4a0c782d1b2252535dcebf5ceeb29291362d078c1c5a16a1f7659475626646ae29a6ef85685a39ab6f119fba182056a6cd95a8106177e623db570a1ec2e094b8ca9ffb0dff9531d2907437850817d05c885efb951cda16ce2a77de844e82fa0e393937ee2790e0b415a82d0709e477ec9c9c7df54e1f9812d079845b6886782d2067e1cabef240ebe8860eadd38cef731cbb5706117d702494ca8d18fd0749453f5ebf28a4b82fc62c54caef75811470a5c3f2a6a5654fc3a50e2881aef66fca035121a43b77b54ab7bb7096122b014fd846530786317555be976e97daaae8c61e0ca6271259fb8c2b45438d96da6c70a8b50c77e6923129360fb63f2a1d70c6630eb854fc6df06c949a0e75ada0c328db03efdf036c530c16d6b9c14d14ece56941fe8a89c6391517f8296a73728b02b0a9d0e78465fbba925777e98879c2e543503fc85d9549286a4d0be7d0b2561492a9ba13fc1a26ba656d3a73c44b87488f3972da9975916005fb50f0ee91d1e45666a278b89770f0adfa06d728ac741027766dae1d6d9bb9020b8d453ad0ad3daac1ede0a18e6666718507b78355bcb50339c8ebbf2f8498458306886487d3f75c4e73087f49f4d7a97888322644c111e95eb2f92fe104465103e5e6ffa4cb52b4c97fd9e9f0229888c1d8c1f752c03cceab66d5733c034aef831b820f0cf88c15d6e94cef03dcca5daea0c47cc3c33964f352a84071ef3e07cf78e02154acf269c99347813dc6db103b5ad6b70236d8ef2078b260e261df30e95cd0a5e5a7a50b3a970cfb86471caa6c058733bd90d7478bac26f7338680d954f12f530e40b9ebd3906f609cbd79d0270caf48e044aff3d553435a74924b96b0b2aaf3fd4881f5a1bfae604b642d1c2438b426d20675fd85ae43d312f1dd5692e25387291d25aaee3d232f0be0cdcc78a41477952f0f4a9ee28251e33b307f215ef80aa53a8e7a7213979c57295407dea1302de0f8ae9a32f5e2642647af4c59751f07b406dd59205c478acadfc00fed4d4788e8126aedbc5823adc93d46f585462a1af62bc93b5c41a3edf86c34b2857ba8264c990577a8534b0d87ed13f9a430bf33a80c5ea57a3015ccfd0c259fc9d6da955c0e62e024cf7bcc901d19c0eaa56dacc1065619cefaa4fa666665f255f73986a60836b1eed8a0734d2d2991e2652d2cb38146dde35e8808d776f32f0c3d2664bc30f4cf6eeb101179055434b778cd2fca0fc14fd2cc7bb4b0aa824e89f211e6aba73e4b000d27ce5d567884f9171c66b21e9e4883b0fab357c370449e5e13598ee6f695229de00791975ae989e007b944a96f67b2be268013e58b5dba8576eb469f200591f534350ee30b530cbb46e6f6762dd30cad0c770ac780a78e059f6f3682d61ad05b3dbe681c79407312e257c860f3f368e24716cfcf0613ea4748dbbb1d12d0e8a438fb90277c70945c2d22e3774bf443938fd3d0bb0230c40dd0bcbf1c9c22fd625b147afc98a4ce9e409e5cc9464fd78a36913df46ba1a88b2894f45a2f2914d11585d62fbda0d79931fd916f1985028663da26fe3267ac14b0d4337e9fa91158cc9331a8895f97ecc2b0d0f9c1daed8d41fc5418060a8fe0ac6dd6e0e7ce834f39b7e70243a2e81745c240e7ed9cf2c17a6e90dc9b6560397d2312fa701a9b64ec25d941072caf513fe4362e70e746c27fc8af534e081e05c87d64f6aa02769e5b90155bc9af84e81e2ad1baf29c69fd9c04002039bf96394f5d8b55ad8bd6a2e738365862491869b0739d15af46d428f7f67392591037e0607ec089a49ce6fef1463d8068598aede3c7c2d0f8f1edd46685806f13ca643d02a53f0d933bdcc9b0fca540bc2653c2d606d98ac59928d7cfcfac52668d466d81ad3a919a05317e729b97492e9d94e7e8ca059895e0646f6c1c99aed0db1e36c2dd664e0dbd89810d6ce42a686e9abf065a60fd597616542736b06ce59cf72101c15f45ce8bea0e0213bce69cdb8e3eb8039b51f64ca1985326f8ad9c01d7c718e11a1737199b7d4616da18afb6663b3a1621c0aba652cd668faa371188ec55f166b34a65d504a3baafd3621b52a30cc3152b611b2fd5771484c7fba1e20846d436bfd6c2b62104785dfe326b8da3d5767ce035484084ab01cf9baaf16c75cb3085d34dde0e2566bd66a4707bb2cba10cd208b3d7b02335acae8bb745d4d6b31037af3443e778f2c9822373a141f8285cec441934f1ee7919521cd9a1546e4fed2dfc9d8aa166ce12a62c66d54b3c15973a82ce73415ce9a83cd2ab663d8950cb7043e55d3f8307f2ea9f083b4c2a46f2d05845f498e44f5ed6b7af227192fa21a0b4f8cf0f22481bd10fb2f3d37c22f604913c3cc73256b90b6e0271cce1ff87338e4076d09d6a4ddb75311a5ea15769c2010e5baa15e96232bb6fc8e16b9acf384d8452f4a21b21cf359d68713e2b2136b764f73c8a1a16144f3bc9bb5b21351f3ab30914b2e4cb285ffa14d3274d2890cd5cfe3a4a03f19fdb232a502953136fe63f014971cf24315421689fce9e3fc7973f916842a8c24f7f4173548fd2e78494804a4879d2fc4ab3a0bf231cd484551f6df86366c61fb6f8aa212b38c5b32fac660730962f5532abd1a4338198d7d337d2013277710e70da3f6fc5b0e708eee4c804b8ca7aee492a7c1cd8d122c6ce0f95249dd794cfa2826723d8d109ef1e78f7908b1bc4e64145e737c7665aaa40ec87601b84dc0955699b8fb382a3461afd61584fe4e6727f21a86bf5862c541a969c5199b86f25f22113e93d8766628e5a56ccff4346246c5914e8ff17289a362462c2ff323677dae6a28f91218e01c61227c5159d6fb9b07b13d788f1d02b892e97491d40b8f11ebc8de7452bae4ca9c996fe00c01fda64e54c9d7528bdd85ac1893eac1e0e75ae7078357c91835a1bb8e8d26eb688dd88f894a47c46ec45b5d92c5c7b1f3ada30dd820225f9fa44041bb0c5b5cf8df26dba23bc2121bd5b0c36af61210f71176d93f8fda6ea0046f9632b00d4c69f62005765bf1fda30e394bd56760728cc5381b9aaf4a71c316c9b1d9efc4d389441570ea82291cb23f79b8d91fa34b7ea15c18ba69002597460ea15fb4b17e34892b345e5c47dbc29943dbe23a7a2cd4912c2c1b04bcda817734fab57cb3ba056cf48360d3478dc52b3e56c1629c93946836a7cd4a3b1e2efa41b96c7e12a4d145e8a2c9521f8da76097dd288036e5593def476816e2f7bc9aa76c0114becaad4179b6c59c68078058e68db67a0ad54dcbc451883bc5ad5167d6be68ab5a3dc118a23d14714fc669e8c8d1267f9922c4c5e598fca38aeedf01e57089b5014f3cf280ad910ea780fb7794e864373437aeed10cc22ddd7b0b3b0985ca4685c26f161ddebd600f006bd7bb868f643a167d8625601b6c741ec7ad78de0b8db601a9186ffffffffffffffffffffffffffffffffffffffe,0xd9e1fc8b5f7ac26519559d66f28414bb01e191b3c3f916bef584ca32ab3acde508297603c32098780dd28214f66b9aa98a6435efad13f879b130f01ba50429ecd7355314c86bdf5a27f0f36)
def b157 : Bank := (157,0x8cf4ddc3a9f6893a050c2817245be570eecbcc5920c8676aae2da3bcd999b3dc5b47556e6130492b1e16094dcc1168df5febec5a20ceca41a1e35640d85532f1d3522deec377b44acb8f4caa1b027ed01721cf362a63f151e2a3f1951b3ce13a02de3db5cbc7e4d183104770ee208c18b27e3d3adbc29a03547cd33f1813dcfcef2063f32cf8ab01651a4b283e9a858f6d91b99d89b6f1a1597c14d2581c1a9dbde4510f9c907f824e7c2289ef6e560e1a2e3be9e50d299e900af50097994b0a797dc745c6357978b0d64135f42cd0beb209ac347a7ab18eecdabde033c80c11a5bda5883013cc07bd5b377f75281a0f263d247266d993892f193c16052bbfcad4ee8d0d2a2c321f59af84c3454b0b1772b53ec9448bbfb0d63b08c9ce4c4371ac37f7448a4d92ca8be7884c663c33f42fcc3c663211e7d1534bab275891ca7a0457caccd4fa881794e246b9357e3511a5367c478656ad6b56a61e23e6ca588ac71b216d94038e6e6b4a9fe54b59d9c700a6da1367d4d980abb52c23707da5be0ec434add5019b2bcd0559491ebf5e2911dd2ee2251ebf5e24a6a82c2f3efe8646b23c10b5a05ad083c4d62617f7cf4324ee3a54c372ff0ca28514c3fd3b0ca971dc9303f6f1645613d40f572c34eaf02bc86a268f6fc06b980c5b41a6f4af60edc1bd4bd960b68c06759bc1ecc3df34c1731aa801558ce832cfbc33783d0a8a67407fab64e3a9649a571c9b57f80b994546e4bcea0851390bff0f18f0ffd09c8a10573d274b3bcaabd234916386ccccd871a24b12f554f734128435b3d48bca6787e97e1e653d12bcdac2148e09dd1258c869db9a95cea5676e584c6922ee41e5b8e134b38a3fd1a71188e58bfc51cd2c871da42fa5454e46f94f27078078393ca7d89ca8a97d1e99039f58540dcce9f198f9733b02a1af9c09972f5bb829824ee48d7c4848fac49dc90650776bd6a950834ec3fb45d1dc183b8ba2dfc372c10a9579f14f3d17401c0e959cce6a5c0e00ba2f3ca3e78a163d53c85737b099d9b990decea13cabc685137dc496e488aaf1684e49c85a3d54449da48efb7989150359ff1a5d86681661ba58ff9ac0a8919fb1069721aef45d6ef04083ddae8bdd613a5823628cd92098d1fa5c8ef969f713a5f8b19049b314e82ff25caac8539742cb4d0ba7284d54e93fd059a340dbb9de195486d8a51b612a987b9ddb02c5b4f7095f2d809e72e4a92549d39e406d3ea43bca76a0fe9bc962563c740002e3c6a4693d97f056eca84a9aee2f15c8997c30fa644ea3d1dd654854f9f349e53117c55082bc3d410aa3e88ca792cf9f689cafc632a3600acbf3f4d401b15318fd4e45bcfa5f4323647ac41cf060f38235e26c4c2fa5f338efdc2a993d0f62908304251bc2f26550efdc777d3d31ac4821cea07d24be05738412358cbcbefeeca2b50a1a44fb7c43308fb7c896142b514dde01fa43a2d0e13f6bbb264ddd6fc870b45c25f803e8b8b5d94dde3210cd02cc2131eeca6eb4745f1e33be4497953894c8966913291ca9e9227dcc7b4047cefb360709ed64a149ade4381b37dcf880bba5e6146e427aaeb348012cd755e42762867a5dc105bfb71947f70629d02e5183bf8a63b7f68209ed24b1210e2e56ddf45a2fbb6a7470848d24b78de91efc59e280517b60c1b7a28051e68fde25ec5a9146602ed7b0adb8ef71db50deb740662895a0bbc948b80cb62f79734b3a7bd1b4c0744a4f74063be93903bd5a5f038241c0fa5abdc09c97dc6377c50bd73379392a94000a552727b33af428fba2605613fcf3d106d66b6d66b608bcf3fc86a0641ee1292f2ee181d24ceb5cc92e061dd3d2521de74e670ebd99484123f8661fc4821299bd70e672f19fe3e1ad72695448c1e0c48aa593ad61f1fe6200ec1f3b756970d95d462ba9b0e96aedcf8370026410713ef5acabda0a79416f54d6bdf23820997729cce260f10ee1652ff4a687708f06473394ec7ae0219abcd35d588d73ac46aeb2cf566101d781b25f33069ec54aa336f6cc552a37960ccfa4d822b24daf1b51991f6b08435be2662b63d6c93516bc72609b6796b382a07e0541cd69e6d9064e3d75364ec047eb1ee9cc92124ce5de35f880dc9b2a058669c52fa667f1493fc928fe665f4a39661a021170462daabdb7f5293252bfb6f556d1883a211de6eb452f2809139d366cb9c89014f4a2d767b812cd98b20783ac86fddeefd84d707813466cd218ea330247d329b917c76e3e89d94cbe240cc571cea6dd65c73c4c351817a062b0c8f38e9aed95c8db8a9191c3306b89fee77f91d60cc3898951db0cd4fb4ea00f9425b2e3f1d3690a7c015cb7cacc4275e18b39e6b746c86061362ed679cd187ae42ca2f9c753a9baa026c2fd0d901576572b8e7d14819f63dd17553a85868db161a15caae8bbc6f98016826e716cfa9e2a4ab354951e57cda39d905a1e0e598e6e009a2977ce973ee94590076719a707d9f23594d91a0f15467b798aa3c1626ca6b13e68724325e54afee31b8f00f1d8c77f52a7a4c24e09d354612c097fd1c167f9a0e2ffa40d218ab2e5c5a82f434bddce78a070e051e73bbd2c2f415a311cbdba5d374c0dbc414a08f6c0cbb2e976f4e2029d7e737e845262ec700e37464a217ece7eb940a7a935c0b75783b15961a6a3707abb40eb25794329b32bd9790eaf85a4025a1f5709e9bd4cd94c10a17a2af74c3b4c457b7a88cb70cbbd517a14263e4569ea2258bb6d32814cb6dd1a445796a27c71695020fd3b4da1da99e656e16cb72fc102a5a3b0399fac0c8db57239c639c4eadb13035f99c0d22a3ba466418fe32f5b4b6bd31fc60998977151115c88df1696a3547d63c6be2ac56968fb113a88a47565fd86dad300c0edc0c032d6d86fe9ab8959b8407c4452c77dcf28f14f3bee34a223e021d9c71b414cdb4086aefd2fd2fdd5840b6cca0b638886cc266b43f1828b777eeed1418fc2d66433613e0e28626d4629ef85b1e3687de518ad91851c1fe1674ab0a8bfda90b21984d095bfd150d52e687c6fcbc12499708af08fcfc43d443a64920f4fd8f17ac13febf99021a864261584099fd7fc835e8c86b33852c8c117fba3e1f177fa20c4d28733585e8d62fbce88ce1494536ca2928731173df46b173c83f5f0b842a62b8e4b49c7519508743ebf04f64f0f6d52e46cc5d30ca530cba336274ab6f0f24edf433635c0f2e40255ea9009d3c0eb1b30beddaca9eda7026143c4fba05df23c28640e5b79535f0296aeb81bb906d8e37b1c6d82776075d5a50388ebb00ea1e4d96bdc4c323bd69b2785700dd713a319ab22ad4d393083fff043272cad513566317f528b701ba8fa18d1e46278b185f15d80ed14afc0447e6c14fa87e69bcccf659f857ca0d9f88809e88c373d3a38e9368524a16c971c5cbcec3117bbdfca42cd552698e06a1581c6592aacd094fef67c031e3518666daaee6067755b66618ac78c03ed86c2047156e461eedbb76dde189daa38810d86f0653f09f026bee91c95a938977d640f90fca60c691b45ae7214d833e3def1f306ca139d68b62586af95d43bdc80c12e30f0c7483013bdc2ba9f56fdb8661ec297b520e057a81c12b7a50de19876f806fd44b930bb18d6ba3c5d6b18dd0c9d22bf60371f16c03a46ec06dda7396ed80dd89700da3e3a58395667803055d7c6fff63ebaa0c01e66a9c1a17b9cac05191793c99eb5e64f27a26280d4e77a1f12fa48a9787f6c5026640a36fe1e95125f48f829c0f9f548965a7455bf6a8b969a44abe7c0e501aad19e9ebfa2461169096886245fd79798b558d1e78709bb92c6c05b74bb680d8d277643879e2865d1bedcf420c6b6a0c3056d63042f3b7d8ba63482313c42f66fe125ee1de921fd9bd08f23104bde48d19c24dd47f0f46062f0fe2bb24398b127b0c09ce5975a38daf039b6703d6c716ba69ce40c7113a6e423a21669fbe817df966845c42765c88f9b2b0b7c66b36174411e208ba1b3598fb4353679d61a81fdcc5f48995204a9912fa33bf81586b9f62a91b821f0531e69f4be59e3283e10762551bf4bd789927f055b811518a881daa0fe4991ebd2fdd8d02d6384493f447edf88bf248871ad02c6ee630f50a5dbcd1b1a6d492b658d8b3dba50af0c62630e3c35acf455216efdda12a8bcd6b0f1c3191a3b0a4d03dee6c3f6300c6fc3677bc0b250dc584a30ebe2797275c5a81e0568eb93a791f5c3149b7365d44034bcd2bc456a23d4b3d2c022ba6cedd50cb04e0f75e949c33ff30e4a5ebbc1c834c2a8d3f595238c1be763242424c6e7d831c4a9afcb3ffffffffffffffffffffffffffffffffffffffe,0x4f025f5944a84e3ecdcf3b37c7215229afa40f2587ed0535dabd8e0991862641c6f56eb282df8693c097d6512a138fb373cecdf1c8548a6be903c961fb414d76af63826461899071bd5baca0b7e1a)

def bankList : List Bank := [b3,b5,b7,b11,b13,b17,b19,b23,b29,b31,b37,b41,b43,b47,b53,b59,b61,b67,b71,b73,b79,b83,b89,b97,b101,b103,b107,b109,b113,b127,b131,b137,b139,b149,b151,b157]

set_option maxHeartbeats 6000000 in
theorem b3ok : bankCheck b3 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b5ok : bankCheck b5 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b7ok : bankCheck b7 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b11ok : bankCheck b11 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b13ok : bankCheck b13 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b17ok : bankCheck b17 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b19ok : bankCheck b19 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b23ok : bankCheck b23 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b29ok : bankCheck b29 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b31ok : bankCheck b31 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b37ok : bankCheck b37 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b41ok : bankCheck b41 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b43ok : bankCheck b43 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b47ok : bankCheck b47 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b53ok : bankCheck b53 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b59ok : bankCheck b59 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b61ok : bankCheck b61 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b67ok : bankCheck b67 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b71ok : bankCheck b71 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b73ok : bankCheck b73 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b79ok : bankCheck b79 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b83ok : bankCheck b83 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b89ok : bankCheck b89 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b97ok : bankCheck b97 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b101ok : bankCheck b101 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b103ok : bankCheck b103 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b107ok : bankCheck b107 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b109ok : bankCheck b109 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b113ok : bankCheck b113 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b127ok : bankCheck b127 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b131ok : bankCheck b131 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b137ok : bankCheck b137 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b139ok : bankCheck b139 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b149ok : bankCheck b149 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b151ok : bankCheck b151 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem b157ok : bankCheck b157 = true := by decide +kernel

theorem all_banks : ∀ w ∈ bankList, bankCheck w = true := by
  simp [bankList,b3ok,b5ok,b7ok,b11ok,b13ok,b17ok,b19ok,b23ok,b29ok,b31ok,b37ok,b41ok,b43ok,b47ok,b53ok,b59ok,b61ok,b67ok,b71ok,b73ok,b79ok,b83ok,b89ok,b97ok,b101ok,b103ok,b107ok,b109ok,b113ok,b127ok,b131ok,b137ok,b139ok,b149ok,b151ok,b157ok]
end TripleRoot

namespace TripleRoot

def testRow (B o k a : ℕ) (D : Bool) : Bool :=
  let mask := bankList.foldr (fun w b ↦ unitRow B o k a D w ||| b) 0
  mask%(2^B) == 2^B-1

def checkRow (B o k : ℕ) : Bool :=
  (List.range 4).all fun a ↦ testRow B o k a false && testRow B o k a true

def rowLo (k : ℕ) := 14/k+1
def rowHi (k : ℕ) := 100000001/k+1
def sweep (k l u : ℕ) : Prop := ∀ j : ℕ, l≤j → j<u →
  ∃ B o : ℕ, o≤j ∧ j<o+B ∧ checkRow B o k = true

theorem stitch {k l m u : ℕ} (h : sweep k l m) (h' : sweep k m u) : sweep k l u := by
  intro j hl hu
  rcases lt_or_ge j m with hj|hj
  · exact h j hl hj
  exact h' j hj hu

theorem segment_ok {k l u : ℕ} (h : checkRow (u-l) l k = true) : sweep k l u := by
  intro j hl hu
  exact ⟨u-l,l,hl,by omega,h⟩

def sweepAll (l u : ℕ) : Prop := ∀ k : ℕ, l≤k → k<u → sweep k (rowLo k) (rowHi k)

theorem one_ok {k : ℕ} (h : sweep k (rowLo k) (rowHi k)) : sweepAll k (k+1) := by
  intro j hl hu
  rwa [show j=k by omega]

theorem combine_ok {l m u : ℕ} (h : sweepAll l m) (h' : sweepAll m u) : sweepAll l u := by
  intro k hl hu
  rcases lt_or_ge k m with hk|hk
  · exact h k hl hk
  exact h' k hk hu

def batch (l u : ℕ) : Bool := (List.range (u-l)).all fun j ↦
  let k := l+j
  checkRow (rowHi k - rowLo k) (rowLo k) k

theorem batch_ok {l u : ℕ} (h : batch l u = true) : sweepAll l u := by
  intro k hl hu
  have h' := List.all_eq_true.mp h (k-l) (List.mem_range.mpr (by omega))
  apply segment_ok
  rwa [show k=l+(k-l) by omega]
end TripleRoot

namespace TripleRoot

theorem geom_ok {x : ℕ} (hx : 1<x) (n : ℕ) :
    (x^(n+1)-1)/(x-1) = x*((x^n-1)/(x-1))+1 := by
  have h : ∀ k : ℕ, (x^k - 1)/(x-1) = ∑ i ∈ Finset.range k, x^i := by
    intro k
    apply Nat.div_eq_of_eq_mul_right (by omega)
    have hk : 1 ≤ x^k := Nat.one_le_pow _ x (by omega)
    rw [mul_comm]
    zify [hk,show 1≤x by omega]
    exact (geom_sum_mul (x:ℤ) k).symm
  rw [h,h,Finset.sum_range_succ']
  simp [pow_succ',Finset.mul_sum]

theorem tile_bit {u p : ℕ} (hp : 0<p) (hu : u<2^p) (n j : ℕ)
    (h : (u*((2^(n*p)-1)/(2^p-1))).testBit j=true) : u.testBit (j%p)=true := by
  induction n generalizing j with
  | zero => simp at h
  | succ n ih =>
    rw [Nat.mul_comm (n+1),pow_mul,geom_ok (show 1<2^p by exact one_lt_pow₀ (by decide) (by omega)),
        mul_add,mul_one,mul_left_comm, Nat.testBit_two_pow_mul_add _ hu] at h
    split at h
    · rename_i lt
      rwa [Nat.mod_eq_of_lt lt]
    rename_i ge
    rw [← pow_mul, Nat.mul_comm p n] at h
    have hh := ih (j-p) h
    rwa [show j%p=(j-p)%p by
      conv => lhs;rw [← Nat.sub_add_cancel (le_of_not_gt ge),Nat.add_mod_right]]

theorem rotate_bit {u p o j : ℕ} (hp : 0<p) (hu : u<2^p)
    (h : (rotate4 p u o).testBit (j%p)=true) : u.testBit ((o+j)%p)=true := by
  simp only [rotate4,Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_shiftRight] at h
  have hh : u*(2^p+1)=u*((2^(2*p)-1)/(2^p-1)) := by
    have he : 1<2^p := one_lt_pow₀ (by decide) (by omega)
    rw [mul_comm 2 p,pow_mul,geom_ok he 1,pow_one,Nat.div_self (by omega : 0<2^p-1),mul_one]
  rw [hh] at h
  rw [Nat.add_mod]
  exact tile_bit hp hu 2 _ h.2

theorem fold_bit {α : Type} {f : α → ℕ} (s : List α) {i : ℕ}
    (h : (s.foldr (fun x b ↦ f x ||| b) 0).testBit i=true) :
    ∃ x ∈ s, (f x).testBit i=true := by
  induction s with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨x,by simp,h⟩
    obtain ⟨y,hy,hy'⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem x hy,hy'⟩

theorem rootBit_ok {p j : ℕ} (h : (rootBits p).testBit (j%p)=true) :
    ∃ r : ℕ, ¬p ∣ r ∧ r^2 ≡ j [MOD p] := by
  obtain ⟨r,hr,hb⟩ := fold_bit (f:=fun r ↦ if r=0 then 0 else 2^(r^2%p)) (List.range p) h
  have hl := List.mem_range.mp hr
  have hn : r≠0 := by intro he;simp [he] at hb
  refine ⟨r,fun h' ↦ (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h'),?_⟩
  simpa [hn,Nat.testBit_two_pow,Nat.ModEq] using hb

def sqUnit {p : ℕ} (x : ZMod p) : Prop := ∃ r : ZMod p, r≠0 ∧ r^2=x

theorem bit_unit {p j : ℕ} (h : (rootBits p).testBit (j%p)=true) :
    sqUnit (j:ZMod p) := by
  obtain ⟨r,hr,he⟩ := rootBit_ok h
  refine ⟨r,fun e ↦ hr ((ZMod.natCast_eq_zero_iff ..).mp e),?_⟩
  rw [← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr he

theorem bank_ok {p sq lin : ℕ} (h : bankCheck (p,sq,lin)=true) :
    (Nat.Prime p ∧ p%2=1 ∧ 2<p ∧ p≤157) ∧
    (∀ q j : ℕ, q<p → (slice4 sq q p).testBit (j%p)=true →
      sqUnit ((j:ZMod p)^2 + (q:ZMod p))) ∧
    (∀ a j : ℕ, a<4 → (slice4 lin a p).testBit (j%p)=true →
      sqUnit ((coeff4 p a:ZMod p)*(j:ZMod p))) := by
  simp only [bankCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hq⟩,hl⟩ := h
  have hp' := hp.1.pos
  refine ⟨hp,?_,?_⟩
  · intro q j hq' h
    have h' := List.all_eq_true.mp (List.all_eq_true.mp hq q (List.mem_range.mpr hq'))
      (j%p) (List.mem_range.mpr (Nat.mod_lt _ hp'))
    simp only [h,Bool.not_true,Bool.false_or] at h'
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,pow_two] using bit_unit h'
  · intro a j ha h
    have h' := List.all_eq_true.mp (List.all_eq_true.mp hl a (List.mem_range.mpr ha))
      (j%p) (List.mem_range.mpr (Nat.mod_lt _ hp'))
    simp only [h,Bool.not_true,Bool.false_or] at h'
    simpa only [Nat.cast_mul,ZMod.natCast_mod] using bit_unit h'
end TripleRoot

namespace TripleRoot

theorem inv_aux {p k : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (hk : k%p≠0) :
    (k:ZMod p)*(((k%p)^(p-2)%p:ℕ):ZMod p)=1 := by
  have h : (k:ZMod p)≠0 := fun e ↦
    hk (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp e))
  rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_mod,← pow_succ',show p-2+1=p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one h

theorem shift_aux {p k : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (ho : p%2=1)
    (hk : k%p≠0) (c : ℕ) :
    let r := (k%p)^(p-2)%p
    let b := (c*r*r*((p+1)/2))%p
    2*(k:ZMod p)^2*(b:ZMod p)=(c:ZMod p) := by
  intro r b
  have hh : 2*((((p+1)/2):ℕ):ZMod p) = 1 := by
    have h' : 2*((p+1)/2)=p+1 := by omega
    have he := congrArg (fun u : ℕ ↦ (u:ZMod p)) h'
    simpa using he
  have h' : (k:ZMod p)*(r:ZMod p)=1 := inv_aux hp hk
  unfold b
  rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  calc
    _ = (c:ZMod p) * ((k:ZMod p)*(r:ZMod p))^2 * (2*((((p+1)/2):ℕ):ZMod p)) := by ring
    _ = _ := by rw [h',hh]; ring

theorem mul_sqUnit {p : ℕ} [Fact (Nat.Prime p)] {x k : ZMod p} (h : sqUnit x) (hk : k≠0) :
    sqUnit (k^2*x) := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨k*y,mul_ne_zero hk hy,mul_pow _ _ _⟩

theorem core_true {p sq lin k a j : ℕ} (h : bankCheck (p,sq,lin)=true) (ha : a<4)
    (hb : let z := coreRow p k a true sq lin
          z.1.testBit ((z.2+j)%p)=true) :
    sqUnit (((k:ZMod p)*(j:ZMod p))^2+(coeff4 p a:ZMod p)*(j:ZMod p)) := by
  obtain ⟨⟨hp,ho,hl,_⟩,hq,hw⟩ := bank_ok h
  have : Fact p.Prime := ⟨hp⟩
  by_cases hk : k%p=0
  · have he : (k:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero hk)
    have hn : p-2≠0 := by omega
    simp only [coreRow,hk,if_true,zero_pow hn,Nat.zero_mod,mul_zero,zero_mul,zero_add] at hb
    rw [he,zero_mul,zero_pow (by decide : 2≠0),zero_add]
    exact hw a j ha hb
  let c := coeff4 p a
  let r := (k%p)^(p-2)%p
  let b := (c*r*r*((p+1)/2))%p
  let q := (p-b*b%p)%p
  have hx : (k:ZMod p)≠0 := fun e ↦
    hk (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp e))
  have hy : (slice4 sq q p).testBit ((b+j)%p)=true := by
    simpa only [coreRow,hk,if_false,if_true,b,q,r,c] using hb
  have hz := mul_sqUnit (hq q (b+j) (Nat.mod_lt _ hp.pos) hy) hx
  have hq' : (q:ZMod p) = -(b:ZMod p)^2 := by
    unfold q
    rw [ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hp.pos).le,ZMod.natCast_self,zero_sub,
      ZMod.natCast_mod,Nat.cast_mul,pow_two]
  have hu : 2*(k:ZMod p)^2*(b:ZMod p)=(coeff4 p a:ZMod p) := shift_aux hl ho hk c
  rw [Nat.cast_add,hq'] at hz
  rw [← hu]
  convert hz using 1
  ring

theorem core_false {p sq lin k a j : ℕ} (h : bankCheck (p,sq,lin)=true)
    (hb : let z := coreRow p k a false sq lin
          z.1.testBit ((z.2+j)%p)=true) :
    sqUnit (((k:ZMod p)*(j:ZMod p))^2+(coeff4 p a:ZMod p)*(k:ZMod p)) := by
  obtain ⟨⟨hp,_,hl,_⟩,hq,_⟩ := bank_ok h
  have : Fact p.Prime := ⟨hp⟩
  by_cases hk : k%p=0
  · simp [coreRow,hk] at hb
  let c := coeff4 p a
  let r := (k%p)^(p-2)%p
  let q := c*r%p
  have hx : (k:ZMod p)≠0 := fun e ↦
    hk (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp e))
  have hy : (slice4 sq q p).testBit (j%p)=true := by
    simpa only [coreRow,hk,if_false,zero_add,q,r,c,Bool.false_eq_true] using hb
  have hz := mul_sqUnit (hq q j (Nat.mod_lt _ hp.pos) hy) hx
  have h' : (k:ZMod p)*(r:ZMod p)=1 := inv_aux hl hk
  unfold q at hz
  rw [ZMod.natCast_mod,Nat.cast_mul] at hz
  change sqUnit (((k:ZMod p)*(j:ZMod p))^2+(c:ZMod p)*(k:ZMod p))
  convert hz using 1
  linear_combination -(k:ZMod p)*(c:ZMod p)*h'
end TripleRoot

namespace TripleRoot
open OMA.S_oeis_a393710

def inspect (n : ℕ) : Bool := (List.range 42).all fun y ↦
  (List.range y).all fun x ↦
    decide (0<x → x^2+y^2<n → (n-x^2)%y=0 → n=1482 ∧ x=5 ∧ y=31)

theorem inspect_ok {n x y z : ℕ} (hn : n=1482 ∨ n=1722)
    (h : (x,y,z) ∈ sol n) : n=1482 ∧ x=5 ∧ y=31 ∧ z=47 := by
  have hh : inspect n = true := by
    rcases hn with rfl|rfl <;> decide +kernel
  obtain ⟨hx,hxy,hyz,he⟩ := mem.mp h
  have hlt : x^2+y^2<n := by nlinarith
  have h42 : y<42 := by nlinarith [show n≤1722 by omega]
  have hr : (n-x^2)%y=0 := by rw [← he,Nat.add_sub_cancel_left,Nat.mul_mod_right]
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hh y (List.mem_range.mpr h42))
    x (List.mem_range.mpr hxy)
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ht hx hlt hr
  norm_num at he ⊢
  omega

theorem count_one {n : ℕ} (hn : n=1482) : a n=1 := by
  have h₁ : sol n = {(5,31,47)} := by
    ext t
    obtain ⟨x,y,z⟩ := t
    rw [Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨_,rfl,rfl,rfl⟩ := inspect_ok (Or.inl hn) h
      rfl
    · intro h
      rw [h,mem,hn]
      decide
  exact Finset.card_eq_one.mpr ⟨_,h₁⟩

theorem count_zero {n : ℕ} (hn : n=1722) : a n=0 := by
  have h₂ : sol n = ∅ := by
    ext t
    obtain ⟨x,y,z⟩ := t
    simp only [Finset.notMem_empty,iff_false]
    intro h
    have hh := (inspect_ok (Or.inr hn) h).1
    omega
  exact Finset.card_eq_zero.mpr h₂

theorem small_exact : a 1482=1 ∧ a 1722=0 := ⟨count_one rfl,count_zero rfl⟩

def early (p : ℕ) :=
  ((tiled 200001 p (rootBits p % (2^p))) >>> (2*p^2)) <<< (2*p^2)
def earlyMask := (2^1483-1) ||| (2^1722) ||| tiled 200001 4 3 |||
  bankList.foldr (fun w b ↦ early w.1 ||| b) 0

set_option maxHeartbeats 6000000 in
theorem early_check : earlyMask % (2^200001) = 2^200001-1 := by decide +kernel

theorem prefix_done : Prefix := by
  refine ⟨small_exact.1,small_exact.2,?_⟩
  intro n hn hu hne
  have hh := congrArg (fun a : ℕ ↦ a.testBit n) early_check
  have h4 : n<200001 := by omega
  change (earlyMask % (2^200001)).testBit n=(2^200001-1).testBit n at hh
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,h4,decide_true,Bool.true_and] at hh
  simp only [earlyMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hh
  rcases hh with ((h|h)|h)|h
  · omega
  · omega
  · have hb := tile_bit (u:=3) (p:=4) (by decide) (by decide) (n:=(200001+4-1)/4) n h
    apply easy hn
    by_contra h'
    rcases (show n%4=2 ∨ n%4=3 by omega) with h|h <;> rw [h] at hb <;> contradiction
  obtain ⟨⟨p,v⟩,hw,he⟩ := fold_bit (f:=fun w : Bank ↦ early w.1) bankList h
  have hp := (bank_ok (all_banks (p,v) hw)).1
  simp only [early,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,
    decide_eq_true_eq] at he
  rw [Nat.add_sub_of_le he.1] at he
  have hb := tile_bit hp.1.pos (Nat.mod_lt (rootBits p) (by positivity : 0<2^p))
      ((200001+p-1)/p) n he.2
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hb
  obtain ⟨r,hr,hs⟩ := rootBit_ok hb.2
  exact opposite hp.2.1 hr hs he.1
end TripleRoot

namespace TripleRoot

theorem unit_correct {D : Bool} {p sq lin k a j o B : ℕ}
    (hb : bankCheck (p,sq,lin)=true) (ha : a<4) (ho : o≤j)
    (h : (unitRow B o k a D (p,sq,lin)).testBit (j-o)=true) :
    sqUnit (((k:ZMod p)*(j:ZMod p))^2+(coeff4 p a:ZMod p)*((if D then j else k : ℕ):ZMod p)) := by
  let u := coreRow p k a D sq lin
  have hp := (bank_ok hb).1.1.pos
  have ht : u.1 < 2^p := by
    simp only [u,coreRow]
    split
    · split
      · exact Nat.mod_lt _ (by positivity)
      positivity
    exact Nat.mod_lt _ (by positivity)
  have he : rotate4 p u.1 (u.2+o) < 2^p := Nat.mod_lt _ (by positivity)
  have hx := rotate_bit hp ht (tile_bit hp he ((B+p-1)/p) (j-o) h)
  rw [add_assoc,Nat.add_sub_of_le ho] at hx
  cases D
  · exact core_false hb hx
  exact core_true hb ha hx

def primeRoot (n : ℕ) : Prop :=
  ∃ p r : ℕ, p≤311 ∧ p%2=1 ∧ ¬p ∣ r ∧ r^2 ≡ n [MOD p]

theorem row_correct (D : Bool) {n k a j o B : ℕ} (h : checkRow B o k = true)
    (ha : a<4) (ho : o≤j) (hj : j<o+B)
    (he : ∀ p : ℕ, 2<p → (n:ZMod p) =
      ((k:ZMod p)*(j:ZMod p))^2+(coeff4 p a:ZMod p)*((if D then j else k : ℕ):ZMod p)) :
    primeRoot n := by
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha))
  have hx : testRow B o k a D=true := by cases D; exact hh.1; exact hh.2
  have ht := congrArg (fun b : ℕ ↦ b.testBit (j-o)) (eq_of_beq hx)
  have hj' : j-o<B := by omega
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hj',decide_true,Bool.true_and] at ht
  obtain ⟨⟨p,sq,lin⟩,hw,hb⟩ := fold_bit (f:=unitRow B o k a D) bankList ht
  have hbank := all_banks _ hw
  obtain ⟨hp,hm,hl,hp'⟩ := (bank_ok hbank).1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr,hr'⟩ := unit_correct hbank ha ho hb
  rw [← he p hl] at hr'
  refine ⟨p,r.val,by omega,hm,?_,?_⟩
  · rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact hr
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.natCast_zmod_val]
  exact hr'

theorem four_ways {n s d : ℕ}
    (h : n=s^2+d ∨ n+d=s^2 ∨ n=s^2+2*d ∨ n+2*d=s^2) :
    ∃ a : ℕ, a<4 ∧ ∀ p : ℕ, 2<p →
      (n:ZMod p)=(s:ZMod p)^2+(coeff4 p a:ZMod p)*(d:ZMod p) := by
  rcases h with h|h|h|h
  · refine ⟨0,by decide,?_⟩
    intro p hp
    simp [coeff4,h]
  · refine ⟨2,by decide,?_⟩
    intro p hp
    have hh : (n:ZMod p)+(d:ZMod p)=(s:ZMod p)^2 := by exact_mod_cast congrArg (fun v : ℕ ↦ (v:ZMod p)) h
    rw [← hh,show coeff4 p 2=p+1-2 from rfl,Nat.cast_sub (by omega)]
    simp only [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,Nat.cast_ofNat]
    ring
  · refine ⟨1,by decide,?_⟩
    intro p hp
    simp [coeff4,h]
  refine ⟨3,by decide,?_⟩
  intro p hp
  have hh := congrArg (fun v : ℕ ↦ (v:ZMod p)) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [← hh,show coeff4 p 3=p+1-3 from rfl,Nat.cast_sub (by omega)]
  simp only [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem sweep_window (hw : sweepAll 1 10001) : Window := by
  intro n hn _ _ hc
  obtain ⟨s,d,hs,hu,_,hd,h⟩ := hc
  have hds := Nat.le_of_dvd hs hd
  have hl : 14<s := by
    by_contra! he
    have h14 := Nat.pow_le_pow_left he 2
    rcases h with h|h|h|h <;> nlinarith
  obtain ⟨a,ha,he⟩ := four_ways h
  obtain ⟨t,ht⟩ := hd
  have hprod : ∃ k j : ℕ, ∃ D : Bool, 1≤k ∧ k<10001 ∧ s=k*j ∧ d=if D then j else k := by
    rcases lt_or_ge d 10001 with h|h
    · exact ⟨d,t,false,by nlinarith,h,ht,rfl⟩
    have hl : t<10001 := by
      by_contra! h'
      have := Nat.mul_le_mul h h'
      nlinarith
    exact ⟨t,d,true,by nlinarith,hl,ht.trans (mul_comm _ _),rfl⟩
  obtain ⟨k,j,D,hk,hk',hkj,hdj⟩ := hprod
  have h₁ : rowLo k ≤ j := Nat.div_lt_iff_lt_mul hk |>.mpr (by rw [mul_comm,← hkj];exact hl)
  have h₂ : j < rowHi k := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr
    (by rw [mul_comm,← hkj];exact hu))
  obtain ⟨B,o,ho,hj,hb⟩ := hw k hk hk' j h₁ h₂
  apply row_correct D hb ha ho hj
  intro p hp
  rw [he p hp,hkj,hdj,Nat.cast_mul]

end TripleRoot

namespace TripleRoot
open Polynomial Finset

section Jets
variable {K : Type} [CommRing K]

def jet (z w : K) (r s j : ℕ) := (r.descFactorial j : K)*z^(r-j)*w^s

def interp {L : ℕ} (S : ℕ) (z w : Fin L → K) : Matrix (Fin L × Fin S) (Fin L × Fin S) K :=
  Matrix.of fun i j ↦ jet (z j.1) (w j.1) i.1.val i.2.val j.2.val

theorem map_interp {E : Type} [CommRing E] {L : ℕ} (S : ℕ) (z w : Fin L → K) (f : K →+* E) :
    f (interp S z w).det = (interp S (f ∘ z) (f ∘ w)).det := by
  rw [RingHom.map_det]
  congr 1
  ext
  simp [interp,jet]

theorem iter_frozen (P Q : K[X]) (h : derivative Q=0) (j : ℕ) :
    (derivative^[j]) (P*Q) = (derivative^[j]) P * Q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,derivative_mul,h,Function.iterate_succ_apply']
    simp

theorem jet_eval {L : ℕ} [CharP K L] (z c : K) (r s j : ℕ) :
    eval z ((derivative^[j]) (C c * X^(r+L*s))) = c * jet z (z^L) r s j := by
  have hh : derivative (X^(L*s) : K[X]) = 0 := by simp [derivative_X_pow]
  rw [iterate_derivative_C_mul,pow_add,iter_frozen _ _ hh,iterate_derivative_X_pow_eq_C_mul]
  simp [jet,pow_mul]

end Jets

section HermiteField
variable {K : Type} [Field K] {L S : ℕ} [CharP K L]

theorem vanishing_mult (hL : L.Prime) (hS : S≤L) (z : K) (P : K[X])
    (h : ∀ j<S, eval z ((derivative^[j]) P)=0) : (X-C z)^S ∣ P := by
  have hh : X^S ∣ taylor z P := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [taylor_coeff]
    have hf : (j.factorial : K)≠0 := fun e ↦
      (not_le_of_gt (hj.trans_le hS)) (hL.dvd_factorial.mp ((CharP.cast_eq_zero_iff K L _).mp e))
    have hv := h j hj
    rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,eval_smul,nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left hf
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨taylor (-z) Q,?_⟩
  have he := congrArg (taylor (-z)) hQ
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,map_neg,
    sub_eq_add_neg] using he

theorem hermite_zero (hL : L.Prime) (hS : S≤L) (z : Fin L → K)
    (hz : Function.Injective z) (P : K[X]) (hd : P.natDegree<L*S)
    (h : ∀ i, ∀ j<S, eval (z i) ((derivative^[j]) P)=0) : P=0 := by
  let f (i : Fin L) := (X-C (z i))^S
  have hv : ∏ i, f i ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne (hz.ne hij)).isUnit).pow
    exact fun i _ ↦ vanishing_mult hL hS (z i) P (h i)
  by_contra hp
  have ht := natDegree_le_of_dvd hv hp
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C (z i)).pow S)] at ht
  simp at ht
  omega

theorem distinct_exps (i k : Fin L × Fin S)
    (h : i.1.val+L*i.2.val=k.1.val+L*k.2.val) : i=k := by
  have h₀ := congrArg (·%L) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.1.isLt,
    Nat.mod_eq_of_lt k.1.isLt] at h₀
  rw [h₀] at h
  exact Prod.ext (Fin.ext h₀) (Fin.ext (Nat.eq_of_mul_eq_mul_left
    (Nat.zero_lt_of_lt i.1.isLt) (Nat.add_left_cancel h)))

theorem interp_nonzero (hL : L.Prime) (hS : S≤L) (hS' : 0<S) (z w : Fin L → K)
    (hz : Function.Injective z) (hw : ∀ i, w i=(z i)^L) : (interp S z w).det≠0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit,Fintype.linearIndependent_iff]
  intro c hc
  let e (i : Fin L × Fin S) := i.1.val+L*i.2.val
  let P : K[X] := ∑ i : Fin L × Fin S, C (c i)*X^(e i)
  have hd : P.natDegree<L*S := by
    have hl := Nat.mul_pos hL.pos hS'
    suffices P.natDegree ≤ L*S-1 by omega
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    have hi := Nat.mul_le_mul_left L i.2.isLt
    rw [Nat.mul_succ] at hi
    unfold e
    omega
  have hv : P=0 := by
    apply hermite_zero hL hS z hz P hd
    intro i j hj
    have hs := congrFun hc (i,⟨j,hj⟩)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Matrix.row_def,interp,Matrix.of_apply,hw] at hs
    unfold P e
    rw [iterate_derivative_sum,eval_finsetSum]
    simpa only [jet_eval] using hs
  intro i
  have hh := congrArg (fun Q : K[X] ↦ Q.coeff (e i)) hv
  simp only [P,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [Finset.sum_eq_single i] at hh
  · simpa using hh
  · intro j _ hne
    exact if_neg (fun he ↦ hne (distinct_exps i j he).symm)
  · simp

end HermiteField
end TripleRoot

namespace TripleRoot
open Polynomial Finset

section Changing
variable {K I : Type} [CommRing K] [DecidableEq I] [Fintype I]

theorem change_aux (A : Matrix I I K) (f : I → ℕ) (s : Finset I) (B : Matrix I I K)
    (ha : ∀ i ∉ s, B i = A i)
    (hh : ∀ i ∈ s, B i = A i ∨ ∃ j, f j < f i ∧ B i = A i - A j) : B.det=A.det := by
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s f hs
      let D := B.updateRow i (A i)
      have he : D.det=A.det := by
        apply ih (s.erase i) (Finset.erase_ssubset hi)
        · intro j hj
          by_cases hji : j=i
          · simp [D,hji]
          rw [show D j=B j from Matrix.updateRow_ne hji]
          exact ha j (fun e ↦ hj (Finset.mem_erase.mpr ⟨hji,e⟩))
        intro j hj
        obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
        rw [show D j=B j from Matrix.updateRow_ne hji]
        exact hh j hj'
      rw [← he]
      rcases hh i hi with h|⟨j,hf,h⟩
      · simp [D,← h]
      have hji : j≠i := fun e ↦ (ne_of_lt hf) (congrArg f e)
      have hj : j∉s := fun hj ↦ (not_le_of_gt hf) (hm j hj)
      have hD : D j=A j := (Matrix.updateRow_ne hji).trans (ha j hj)
      have h' := Matrix.det_updateRow_add_smul_self D hji.symm (-1:K)
      rw [hD,show D i=A i by simp [D],neg_one_smul,← sub_eq_add_neg,← h] at h'
      simpa [D] using h'
    have he : B=A := by
      ext i j
      rw [ha i (fun e ↦ hs ⟨i,e⟩)]
    rw [he]

theorem change_det (A B : Matrix I I K) (f : I → ℕ)
    (h : ∀ i, B i = A i ∨ ∃ j, f j < f i ∧ B i = A i - A j) : B.det=A.det :=
  change_aux A f univ B (by simp) (fun i _ ↦ h i)

theorem row_factor (A : Matrix I I K) (x : K) (h : I → ℕ)
    (hv : ∀ i j, x^(h i) ∣ A i j) : x^(∑ i, h i) ∣ A.det := by
  choose g hg using hv
  let D := Matrix.of g
  have he : A=Matrix.of fun i j ↦ x^(h i)*D i j := by ext i j;exact hg i j
  rw [he,Matrix.det_mul_column,← Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _
end Changing

section LocalOrder
variable {K : Type} [CommRing K]

def jetDvd (z x : K) (P : K[X]) := ∀ j : ℕ, x ∣ eval z ((derivative^[j]) P)

theorem jetDvd_mul {P Q : K[X]} {z x y : K} (h : jetDvd z x P) (h' : jetDvd z y Q) :
    jetDvd z (x*y) (P*Q) := by
  intro j
  rw [iterate_derivative_mul,eval_finsetSum]
  apply Finset.dvd_sum
  intro k _
  rw [eval_smul,nsmul_eq_mul,eval_mul]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (h _) (h' _)) _

theorem jetDvd_pow {P : K[X]} {z x : K} (h : jetDvd z x P) (m : ℕ) :
    jetDvd z (x^m) (P^m) := by
  induction m with
  | zero => intro i;rw [pow_zero];exact one_dvd _
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact jetDvd_mul ih h

theorem jetDvd_base {p : ℕ} {z w : K} (hp : (p:K) ∣ z^p-w) :
    jetDvd z (p:K) (X^p-C w) := by
  rintro (_|j)
  · simpa using hp
  rw [Function.iterate_succ_apply,map_sub,derivative_C,sub_zero,derivative_X_pow,
    iterate_derivative_C_mul,eval_mul,eval_C]
  exact dvd_mul_right _ _

noncomputable def layer (p h r s : ℕ) (w : K) :=
  (C (w^s) * X^(r-p*h)) * (X^p-C w)^h

theorem jetDvd_layer {p : ℕ} {z w : K} (hp : (p:K) ∣ z^p-w) (h r s : ℕ) :
    jetDvd z ((p:K)^h) (layer p h r s w) := by
  have hh : jetDvd z 1 (C (w^s) * X^(r-p*h)) := fun _ ↦ one_dvd _
  simpa [layer] using jetDvd_mul hh (jetDvd_pow (jetDvd_base hp) h)

theorem layer_zero (p r s j : ℕ) (z w : K) :
    eval z ((derivative^[j]) (layer p 0 r s w)) = jet z w r s j := by
  simp only [layer,jet,mul_zero, Nat.sub_zero,pow_zero,mul_one,iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem layer_next {p h r : ℕ} (hr : p*(h+1)≤r) (s : ℕ) (w : K) :
    layer p (h+1) r s w = layer p h r s w - layer p h (r-p) (s+1) w := by
  rw [Nat.mul_succ] at hr
  have h₁ : r-p*h=(r-p*(h+1))+p := by rw [Nat.mul_succ];omega
  have h₂ : r-p-p*h=r-p*(h+1) := by rw [Nat.mul_succ];omega
  unfold layer
  rw [h₁,h₂,pow_add,pow_succ,pow_succ,map_mul]
  ring

end LocalOrder
end TripleRoot

namespace TripleRoot
open Polynomial Finset

section PHeight
variable {K : Type} [CommRing K] {L S : ℕ}

def heightP (p : ℕ) (i : Fin L × Fin S) := min (i.1.val/p) (S-1-i.2.val)

def totalP (p L S : ℕ) := ∑ i : Fin L × Fin S, heightP p i

noncomputable def layerM (p h S : ℕ) (z w : Fin L → K) :
    Matrix (Fin L × Fin S) (Fin L × Fin S) K :=
  Matrix.of fun i j ↦ eval (z j.1) ((derivative^[j.2.val])
    (layer p (min h (heightP p i)) i.1.val i.2.val (w j.1)))

theorem layerM_step {p : ℕ} (hp : 0<p) (S h : ℕ) (z w : Fin L → K) :
    (layerM p (h+1) S z w).det = (layerM p h S z w).det := by
  apply change_det _ _ (fun i ↦ i.1.val)
  intro i
  rcases le_or_gt (heightP p i) h with hl|hl
  · left
    funext j
    simp only [layerM,Matrix.of_apply,min_eq_right hl,min_eq_right (Nat.le_succ_of_le hl)]
  right
  have hr : p*(h+1) ≤ i.1.val := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (by unfold heightP at hl;omega)
  have hs : i.2.val + 1 < S := by unfold heightP at hl;omega
  have hp' : p ≤ i.1.val := by rw [Nat.mul_succ] at hr;omega
  let k : Fin L × Fin S := (⟨i.1.val-p,by omega⟩,⟨i.2.val+1,hs⟩)
  have hk : h≤heightP p k := by
    apply le_min
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm h p]
      rw [Nat.mul_succ] at hr
      change p*h ≤ i.1.val-p
      omega
    unfold heightP at hl
    change h≤ S-1-(i.2.val+1)
    omega
  refine ⟨k,show i.1.val-p < i.1.val by omega,?_⟩
  funext j
  simp only [layerM,Matrix.of_apply,min_eq_left (show h+1≤heightP p i from hl),
    min_eq_left hl.le,min_eq_left hk,Pi.sub_apply,layer_next hr,iterate_derivative_sub,eval_sub]
  rfl

theorem layerM_det {p : ℕ} (hp : 0<p) (S h : ℕ) (z w : Fin L → K) :
    (layerM p h S z w).det = (interp S z w).det := by
  induction h with
  | zero =>
    congr 1
    ext i j
    simp [layerM,interp,layer_zero]
  | succ h ih => exact (layerM_step hp S h z w).trans ih

theorem interp_local {p : ℕ} (hp : 0<p) (S : ℕ) (z w : Fin L → K)
    (hw : ∀ i, (p:K) ∣ (z i)^p-w i) : (p:K)^totalP p L S ∣ (interp S z w).det := by
  rw [← layerM_det hp S S z w]
  apply row_factor
  intro i j
  have hi : heightP p i ≤ S := by unfold heightP;omega
  simp only [layerM,Matrix.of_apply,min_eq_right hi]
  exact jetDvd_layer (hw j.1) (heightP p i) i.1.val i.2.val j.2.val
end PHeight
end TripleRoot

namespace TripleRoot
open QuadraticAlgebra

abbrev QI (n : ℕ) := QuadraticAlgebra ℤ (n:ℤ) 0
abbrev QF (n p : ℕ) := QuadraticAlgebra (ZMod p) (n:ZMod p) 0

def redQ (n p : ℕ) : QI n →+* QF n p where
  toFun z := ⟨(z.re:ZMod p),(z.im:ZMod p)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp
  map_mul' := by intro x y; ext <;> simp

theorem redQ_ker (n p : ℕ) (x : QI n) : redQ n p x = 0 ↔ (p:QI n) ∣ x := by
  rw [← map_natCast (algebraMap ℤ (QI n)) p,QuadraticAlgebra.algebraMap_dvd_iff]
  simp [redQ,QuadraticAlgebra.ext_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem irreducibleQ {n p : ℕ} [Fact (Nat.Prime p)] (h : R n p=0) :
    ∀ r : ZMod p, r^2 ≠ (n:ZMod p)+0*r := by
  intro r he
  have hh : r.val ∈ mods n p := by
    rw [in_mods, ← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.natCast_zmod_val]
    exact ⟨r.val_lt,by simpa using he⟩
  exact (ne_of_gt (Finset.card_pos.mpr ⟨_,hh⟩)) h

theorem frob_omega {n p : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (h : R n p=0) :
    (QuadraticAlgebra.omega:QF n p)^p = -QuadraticAlgebra.omega := by
  have hir : ∀ r : ZMod p, r^2 ≠ (n:ZMod p) := by simpa using irreducibleQ h
  have hn : (n:ZMod p)≠0 := by
    intro e
    apply hir 0
    simp [e]
  have hz : (n:ZMod p)^(p/2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hn with he|he
    · obtain ⟨r,hr⟩ := (ZMod.euler_criterion p hn).mpr he
      exact (hir r (by rw [hr,pow_two])).elim
    exact he
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : 2*(p/2)+1=p := by obtain ⟨u,hu⟩:=ho;omega
  conv => lhs;arg 2;rw [← he]
  rw [pow_succ,pow_mul,pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero,
    ← map_pow,hz,map_neg,map_one,neg_one_mul]

theorem frob_pair {n p : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (h : R n p=0)
    (x y : ZMod p) : (⟨x,y⟩:QF n p)^p = ⟨x,-y⟩ := by
  have : CharP (QF n p) p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) (QF n p)) p (by omega)
  rw [mk_eq_add_smul_omega, mk_eq_add_smul_omega x (-y)]
  rw [Algebra.smul_def,Algebra.smul_def,add_pow_char,mul_pow,← map_pow,← map_pow,
    ZMod.pow_card,ZMod.pow_card,frob_omega hp h,map_neg,neg_mul,mul_neg]

theorem frob_lift {n p : ℕ} [Fact (Nat.Prime p)] (hp : 2<p) (h : R n p=0)
    (u v : ℕ) : (p:QI n) ∣ (⟨u,v⟩:QI n)^p-⟨u,-(v:ℤ)⟩ := by
  rw [← redQ_ker,map_sub,sub_eq_zero,map_pow]
  simpa [redQ] using frob_pair hp h (u:ZMod p) (v:ZMod p)

theorem norm_reduction (n p : ℕ) (x : QI n) :
    QuadraticAlgebra.norm (redQ n p x) = ((QuadraticAlgebra.norm x : ℤ) : ZMod p) := by
  simp [redQ,QuadraticAlgebra.norm_def]

def qp {L : ℕ} (n : ℕ) (u v : Fin L → ℕ) (i : Fin L) : QI n := ⟨u i,v i⟩
def qm {L : ℕ} (n : ℕ) (u v : Fin L → ℕ) (i : Fin L) : QI n := ⟨u i,-(v i:ℤ)⟩
def delta {L : ℕ} (S n : ℕ) (u v : Fin L → ℕ) :=
  (QuadraticAlgebra.norm ((interp S (qp n u v) (qm n u v)).det)).natAbs

theorem delta_pos {n L S : ℕ} (hL : L.Prime) (hl : 2<L) (hi : R n L=0)
    (hs : S≤L) (hs₀ : 0<S) (u v : Fin L → ℕ) (hu : ∀ i, u i < L)
    (hv : ∀ i, v i < L) (hinj : ∀ i j, u i=u j → v i=v j → i=j) :
    0 < delta S n u v := by
  have : Fact L.Prime := ⟨hL⟩
  have : Fact (∀ r : ZMod L, r^2≠(n:ZMod L)+0*r) := ⟨irreducibleQ hi⟩
  have : CharP (QF n L) L := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod L) (QF n L)) L hL.ne_zero
  have hz : Function.Injective (redQ n L ∘ qp n u v) := by
    intro i j he
    simp [redQ,qp,QuadraticAlgebra.ext_iff,ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (hu i),Nat.mod_eq_of_lt (hu j),Nat.mod_eq_of_lt (hv i),
      Nat.mod_eq_of_lt (hv j)] at he
    exact hinj i j he.1 he.2
  have hw : ∀ i, (redQ n L ∘ qm n u v) i = ((redQ n L ∘ qp n u v) i)^L := by
    intro i
    simpa [redQ,qp,qm] using (frob_pair hl hi (u i:ZMod L) (v i:ZMod L)).symm
  have ht := interp_nonzero hL hs hs₀ _ _ hz hw
  rw [← map_interp] at ht
  have hd := mt (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp) ht
  rw [norm_reduction] at hd
  apply Int.natAbs_pos.mpr
  intro h
  exact hd (by rw [h,Int.cast_zero])

theorem delta_dvd {n p L : ℕ} (hp : p.Prime) (hl : 2<p) (hi : R n p=0)
    (S : ℕ) (u v : Fin L → ℕ) : p^(2*totalP p L S) ∣ delta S n u v := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := interp_local hp.pos S (qp n u v) (qm n u v) (fun i ↦ frob_lift hl hi _ _)
  unfold delta
  rw [← Int.natCast_dvd,hx,map_mul,map_pow,QuadraticAlgebra.norm_natCast,
    Nat.cast_pow,pow_mul]
  exact dvd_mul_right _ _
end TripleRoot

namespace TripleRoot
open Finset Real

theorem fin_sum (m : ℕ) : (∑ i : Fin m, (i.val:ℝ))=(m:ℝ)*(m-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i:ℝ))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem jet_bound {L r : ℕ} (hr : r<L) {T z w : ℝ} (ht : 0<T)
    (hz : |z|≤T) (hw : |w|≤T) (s j : ℕ) :
    |jet z w r s j| ≤ exp (((r:ℝ)+s)*log T+(j:ℝ)*(log L-log T)) := by
  by_cases hj : r<j
  · simp [jet,Nat.descFactorial_eq_zero_iff_lt.mpr hj,(exp_pos _).le]
  have hp : 0<(L:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hr)
  rw [show ((r:ℝ)+s)*log T+(j:ℝ)*(log L-log T) =
    (j:ℝ)*log L+((r-j:ℕ):ℝ)*log T+(s:ℝ)*log T by
      rw [Nat.cast_sub (le_of_not_gt hj)];ring,exp_add,exp_add,
    exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log hp,exp_log ht]
  rw [jet,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (Nat.cast_nonneg _)]
  gcongr
  exact_mod_cast (Nat.descFactorial_le_pow r j).trans (Nat.pow_le_pow_left hr.le j)

theorem index_sum {L S : ℕ} (σ : Equiv.Perm (Fin L × Fin S)) (T : ℝ) :
    (∑ i, ((((σ i).1.val:ℝ)+(σ i).2.val)*log T+(i.2.val:ℝ)*(log L-log T))) =
      (L:ℝ)*S/2*((L-1)*log T+(S-1)*log L) := by
  rw [sum_add_distrib,Equiv.sum_comp σ (fun i ↦ ((i.1.val:ℝ)+i.2.val)*log T),
    ← sum_mul,← sum_mul,sum_add_distrib]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,fin_sum,
    ← mul_sum]
  ring

theorem det_bound {L S : ℕ} (hl : 0<L) (hs : S≤L) (z w : Fin L → ℝ) {T : ℝ} (ht : 1≤T)
    (hz : ∀ i, |z i|≤T) (hw : ∀ i, |w i|≤T) :
    |(interp S z w).det| ≤ exp ((L:ℝ)*S/2*(L*log T+S*log L+4*log L)) := by
  have hp : 0<(L:ℝ) := by exact_mod_cast hl
  have hL : 0≤log (L:ℝ) := log_nonneg (by exact_mod_cast (show 1≤L from hl))
  have hT := log_nonneg ht
  let A := (L:ℝ)*S/2*((L-1)*log T+(S-1)*log L)
  have hb : ∀ σ : Equiv.Perm (Fin L × Fin S), |(↑↑(Equiv.Perm.sign σ) : ℝ) *
      ∏ i, (interp S z w) (σ i) i| ≤ exp A := by
    intro σ
    have hsign : |(↑↑(Equiv.Perm.sign σ) : ℝ)|=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [abs_mul,hsign,one_mul,Finset.abs_prod,show A=_ from (index_sum σ T).symm,exp_sum]
    apply Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _)
    intro i _
    exact jet_bound (σ i).1.isLt (by linarith : 0<T) (hz i.1) (hw i.1) _ _
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun σ _ ↦ hb σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul]
  have hf : ((L*S).factorial:ℝ) ≤ exp (((L*S:ℕ):ℝ)*(2*log L)) := by
    rw [exp_nat_mul,two_mul,exp_add,exp_log hp]
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left L (by omega : S≤L)) _)
  apply (mul_le_mul_of_nonneg_right hf (exp_pos A).le).trans
  rw [← exp_add,Real.exp_le_exp,Nat.cast_mul]
  unfold A
  nlinarith [mul_nonneg (by positivity : 0≤(L:ℝ)*S) hL,
    mul_nonneg (by positivity : 0≤(L:ℝ)*S) hT]

noncomputable def realQ {n : ℕ} {x : ℝ} (h : x^2=(n:ℝ)) : QI n →+* ℝ where
  toFun z := z.re+z.im*x
  map_zero' := by simp
  map_one' := by change ((1:ℤ):ℝ) + ((0:ℤ):ℝ)*x = 1; simp
  map_add' := by intro z w; simp; ring
  map_mul' := by intro z w; simp; rw [← h]; ring

theorem abs_norm {n : ℕ} {B : ℝ} (hb : B^2=(n:ℝ)) (z : QI n) :
    ((QuadraticAlgebra.norm z).natAbs:ℝ) =
      |realQ hb z| * |realQ ((neg_sq B).trans hb) z| := by
  rw [← abs_mul,← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
  congr 1
  simp [realQ,QuadraticAlgebra.norm_def]
  rw [← hb]
  ring

theorem delta_le {n L S : ℕ} (hl : 0<L) (hs : S≤L) (u v : Fin L → ℕ)
    {T B : ℝ} (ht : 1≤T) (hb : B^2=(n:ℝ)) (hb' : 0≤B)
    (huv : ∀ i, (u i:ℝ)+v i*B≤T) :
    (delta S n u v:ℝ) ≤ exp ((L:ℝ)*S*(L*log T+S*log L+4*log L)) := by
  rw [delta,abs_norm hb,map_interp,map_interp]
  have h' (x : ℝ) (he : x^2=(n:ℝ)) (hx : |x|=B) (i : Fin L) :
      |(realQ he ∘ qp n u v) i|≤T ∧ |(realQ he ∘ qm n u v) i|≤T := by
    simp only [Function.comp_apply,qp,qm,realQ,RingHom.coe_mk,MonoidHom.coe_mk,
      OneHom.coe_mk,Int.cast_natCast,Int.cast_neg]
    constructor
    · apply (abs_add_le _ _).trans
      rw [abs_mul,hx,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
      exact huv i
    apply (abs_add_le _ _).trans
    rw [abs_mul,hx,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact huv i
  have ha := h' B hb (abs_of_nonneg hb')
  have hc := h' (-B) ((neg_sq B).trans hb) (by rw [abs_neg,abs_of_nonneg hb'])
  apply le_trans (mul_le_mul (det_bound hl hs _ _ ht (fun i ↦ (ha i).1) (fun i ↦ (ha i).2))
    (det_bound hl hs _ _ ht (fun i ↦ (hc i).1) (fun i ↦ (hc i).2))
    (abs_nonneg _) (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (by congr 1;ring)
end TripleRoot

namespace TripleRoot
open Real

theorem choose_grid {L : ℕ} {B : ℝ} (hb : 1≤B) (hl : B≤L) :
    ∃ u v : Fin L → ℕ, (∀ i, u i < L) ∧ (∀ i, v i < L) ∧
      (∀ i j, u i=u j → v i=v j → i=j) ∧
      (∀ i, (u i:ℝ) + v i*B ≤ 2*√((L:ℝ)*B)) := by
  have hp : 0<B := by linarith
  have hL : 0<(L:ℝ) := by linarith
  let a := √((L:ℝ)*B)
  let b := √((L:ℝ)/B)
  have ha : 0≤a := sqrt_nonneg _
  have hbb : 0≤b := sqrt_nonneg _
  have h₁ : b*B=a := by
    apply (sq_eq_sq₀ (by positivity) ha).mp
    rw [mul_pow,show b^2=(L:ℝ)/B from Real.sq_sqrt (by positivity),
      show a^2=L*B from Real.sq_sqrt (by positivity)]
    field_simp
  have h₂ : a*b=L := by
    rw [← h₁,show b*B*b=b^2*B by ring,show b^2=(L:ℝ)/B from Real.sq_sqrt (by positivity)]
    field_simp
  have ha' : a≤L := (sq_le_sq₀ ha hL.le).mp (by
    rw [show a^2=L*B from Real.sq_sqrt (by positivity)]
    nlinarith)
  have hb' : b≤L := le_trans (by nlinarith [h₁] : b≤a) ha'
  have hs : L ≤ ⌈a⌉₊ * ⌈b⌉₊ := by
    have := mul_le_mul (Nat.le_ceil a) (Nat.le_ceil b) hbb (Nat.cast_nonneg _)
    rw [h₂] at this
    exact_mod_cast this
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin L) (β:=Fin ⌈a⌉₊ × Fin ⌈b⌉₊) (by simpa using hs)
  refine ⟨fun i ↦ (f i).1.val,fun i ↦ (f i).2.val,?_,?_,?_,?_⟩
  · exact fun i ↦ (f i).1.isLt.trans_le (Nat.ceil_le.mpr ha')
  · exact fun i ↦ (f i).2.isLt.trans_le (Nat.ceil_le.mpr hb')
  · exact fun i j hu hv ↦ f.injective (Prod.ext (Fin.ext hu) (Fin.ext hv))
  intro i
  have hu := Nat.lt_ceil.mp (f i).1.isLt
  have hv := Nat.lt_ceil.mp (f i).2.isLt
  change ((f i).1.val:ℝ)+(f i).2.val*B≤2*a
  nlinarith
end TripleRoot

namespace TripleRoot
open Finset Real

theorem sum_sq_lb (m : ℕ) :
    (∑ i : Fin m, (i.val:ℝ)^2) ≤ (m:ℝ)^3/3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i:ℝ)^2)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem val_sum {p L S : ℕ} (hp : 0<p) (r : Fin L) :
    (S:ℝ)*(r.val:ℝ)/p-S-(r.val:ℝ)^2/(p:ℝ)^2 ≤
      ∑ j : Fin S, (heightP p (r,j):ℝ) := by
  let f := r.val/p
  have h : (f:ℝ)*(S-f) ≤ ∑ j : Fin S, (heightP p (r,j):ℝ) := by
    rw [show (∑ j : Fin S, (heightP p (r,j):ℝ)) =
        ∑ s ∈ range S, ((min f (S-1-s) : ℕ):ℝ) from
        Fin.sum_univ_eq_sum_range (fun s ↦ ((min f (S-1-s):ℕ):ℝ)) S]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.sub_le S f)) (fun i _ _ ↦ Nat.cast_nonneg _))
    have hh : ∑ s ∈ range (S-f), ((min f (S-1-s):ℕ):ℝ) = ((S-f:ℕ):ℝ)*f := by
      calc
        _ = ∑ _s ∈ range (S-f), (f:ℝ) := by
          apply sum_congr rfl
          intro s hs
          rw [min_eq_left (by have := mem_range.mp hs;omega)]
        _ = _ := by simp
    rw [hh,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _ )
    by_cases hf : f≤S
    · rw [Nat.cast_sub hf]
    have hf2 : (S:ℝ)≤f := by exact_mod_cast le_of_not_ge hf
    exact (sub_nonpos.mpr hf2).trans (by positivity)
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have h1 : (f:ℝ) ≤ (r.val:ℝ)/p := (le_div_iff₀ hp').mpr (by
    exact_mod_cast Nat.div_mul_le_self r.val p)
  have h2 : (r.val:ℝ)/p ≤ (f:ℝ)+1 := (div_le_iff₀ hp').mpr (by
    exact_mod_cast (show r.val ≤ (f+1)*p by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add hp).le))
  apply le_trans _ h
  rw [← div_pow,mul_div_assoc]
  nlinarith [sq_le_sq₀ (by positivity : 0≤(f:ℝ)) (by positivity : 0≤(r.val:ℝ)/p) |>.mpr h1,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) S)]

theorem val_lower {p L S : ℕ} (hp : 0<p) (hl : 0<L) (hs : 0<S) :
    1/(p:ℝ) ≤ (2*totalP p L S:ℝ)/((L:ℝ)^2*S)+(2+1/(p:ℝ))/L+2*L/(3*S*(p:ℝ)^2) := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hl' : 0<(L:ℝ) := by exact_mod_cast hl
  have hs' : 0<(S:ℝ) := by exact_mod_cast hs
  have hh := sum_le_sum (s:=univ) (fun r (_ : r∈(univ:Finset (Fin L))) ↦ val_sum (S:=S) hp r)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,←sum_div,← mul_sum,fin_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hv : ((totalP p L S):ℝ) = ∑ r : Fin L, ∑ j : Fin S, (heightP p (r,j):ℝ) := by
    rw [totalP,Fintype.sum_prod_type]
    push_cast
    rfl
  rw [← hv] at hh
  have he := div_le_div_of_nonneg_right (sum_sq_lb L) (sq_nonneg (p:ℝ))
  have hw : S*((L:ℝ)*(L-1)/2)/p-L*S-((L:ℝ)^3/3)/(p:ℝ)^2 ≤ totalP p L S := by
    linarith
  field_simp at hw ⊢
  linarith
end TripleRoot

namespace TripleRoot
open Finset Real

theorem factor_log {n : ℕ} (hn : 0<n) :
    log (n:ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p := by
  have h : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p))=(n:ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
  have hf (p : ℕ) (hp : p∈n.primeFactors) : (p:ℝ)^(n.factorization p)≠0 := by
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  conv => lhs;rw [← h,log_prod hf]
  simp only [Real.log_pow]

theorem valuation_log {n : ℕ} {E : Finset ℕ} (e : ℕ → ℕ) (hn : 0<n)
    (hp : ∀ p ∈ E, Nat.Prime p) (hd : ∀ p ∈ E, p^(e p) ∣ n) :
    ∑ p ∈ E, (e p:ℝ)*log p ≤ log (n:ℝ) := by
  have hu : ∑ p ∈ E, (n.factorization p:ℝ)*log p ≤ log (n:ℝ) := by
    rw [factor_log hn]
    calc
      _ = ∑ p ∈ E ∩ n.primeFactors, (n.factorization p:ℝ)*log p := by
        symm
        apply Finset.sum_subset (inter_subset_left ..)
        intro p h he
        have h' : n.factorization p = 0 := by
          by_contra ht
          exact he (mem_inter.mpr ⟨h,Finsupp.mem_support_iff.mpr ht⟩)
        simp [h']
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun p _ _ ↦
        mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  apply le_trans _ hu
  apply sum_le_sum
  intro p h
  have he := ((hp p h).pow_dvd_iff_le_factorization hn.ne').mp (hd p h)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Real.log_natCast_nonneg _)

theorem fact_log (n : ℕ) :
    log (n.factorial:ℝ) = ∑ p ∈ ps (n:ℝ), (n.factorial.factorization p:ℝ)*log p := by
  have h : n.factorial.primeFactors=ps (n:ℝ) := by
    ext p
    rw [Nat.mem_primeFactors,in_ps (Nat.cast_nonneg n),Nat.cast_le]
    constructor
    · exact fun ⟨hp,hd,_⟩ ↦ ⟨hp,hp.dvd_factorial.mp hd⟩
    exact fun ⟨hp,hl⟩ ↦ ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩
  rw [factor_log (Nat.factorial_pos n),h]

theorem factorial_floor {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n:ℝ)/p-1 ≤ (n.factorial.factorization p:ℝ) ∧
    (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/p + 2*n/(p:ℝ)^2 := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hpp : (0:ℝ)<p := by linarith
  have hf : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (by omega : Nat.log p n < Nat.log p n + 2)]
    simpa using Finset.single_le_sum (f:=fun i ↦ n / p^i) (fun _ _ ↦ Nat.zero_le _)
      (show 1∈Ico 1 (Nat.log p n+2) by simp)
  constructor
  · apply le_trans _ (Nat.cast_le.mpr hf)
    rw [sub_le_iff_le_add,div_le_iff₀ hpp]
    exact_mod_cast (show n≤(n/p+1)*p by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add hp.pos).le)
  apply le_trans (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp n))
  have hq : ((n/(p-1):ℕ):ℝ) ≤ n/((p:ℝ)-1) := by
    rw [le_div_iff₀ (by linarith : 0<(p:ℝ)-1)]
    have h : 1≤p := hp.pos
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub h]
    exact_mod_cast (Nat.div_mul_le_self n (p-1))
  apply hq.trans
  have hpm : 0<(p:ℝ)-1 := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) n)]

theorem log_factorial_bound {n : ℕ} (hn : 0<n) :
    (n:ℝ)*log n-n ≤ log (n.factorial:ℝ) ∧ log (n.factorial:ℝ) ≤ (n:ℝ)*log n := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
        (by have := Nat.factorial_pos n;positivity)]
      by_cases h : n=0
      · simp [h]
      have hn' : 0<(n:ℝ) := by positivity
      have he := log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
      rw [Real.log_div (by positivity) hn'.ne'] at he
      have ha := mul_le_mul_of_nonneg_left he hn'.le
      rw [show (n:ℝ)*(((n:ℝ)+1)/n-1)=1 by field_simp;ring] at ha
      linarith [ih (by omega)]
  · rw [← log_pow]
    have := Nat.factorial_pos n
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def mwt (p : ℕ) := log (p:ℝ)/p
noncomputable def M (X : ℝ) := ∑ p ∈ ps X, mwt p

theorem mwt_nonneg (p : ℕ) : 0 ≤ mwt p :=
  div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)

theorem theta_bound {x : ℝ} (hx : 0≤x) (E : Finset ℕ) (h : E ⊆ ps x) :
    ∑ p ∈ E, log (p:ℝ) ≤ 7/5*x := by
  apply le_trans _ ((Chebyshev.theta_le_log4_mul_x hx).trans
    (mul_le_mul_of_nonneg_right (show log 4 ≤ 7/5 by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num
      linarith [log_two_lt_d9]) hx))
  rw [Chebyshev.theta_eq_sum_Icc]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ log_natCast_nonneg _)
  intro p hp
  obtain ⟨hm,hp'⟩ := mem_filter.mp (h hp)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hm).2⟩,hp'⟩

theorem mertens_nat {n : ℕ} (hn : 0<n) :
    log (n:ℝ)-5 ≤ M (n:ℝ) ∧ M (n:ℝ) ≤ log (n:ℝ)+7/5 := by
  have hn' : 0<(n:ℝ) := by positivity
  have ha := log_factorial_bound hn
  have hm : (n:ℝ)*M n - ∑ p ∈ ps n, log (p:ℝ) ≤ log (n.factorial:ℝ) := by
    rw [M,mul_sum,←sum_sub_distrib,fact_log]
    apply sum_le_sum
    intro p h
    have he := (factorial_floor ((in_ps hn'.le).mp h).1 n).1
    apply le_trans _ (mul_le_mul_of_nonneg_right he (log_natCast_nonneg p))
    unfold mwt
    exact le_of_eq (by ring)
  have hh : log (n.factorial:ℝ) ≤ (n:ℝ)*M n + n/2 * ∑ p ∈ ps n, 4*log (p:ℝ)/(p:ℝ)^2 := by
    rw [fact_log,M,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p h
    have he := (factorial_floor ((in_ps hn'.le).mp h).1 n).2
    apply (mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)).trans
    unfold mwt
    exact le_of_eq (by ring)
  have hl : ∑ p ∈ ps n, 4*log (p:ℝ)/(p:ℝ)^2 ≤ 8 := by
    apply le_trans _ (sum_loss ⌊(n:ℝ)⌋₊)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro p _ _
    have := log_natCast_nonneg p
    positivity
  have ht := theta_bound hn'.le (ps n) (by rfl)
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    linarith [mul_le_mul_of_nonneg_left hl hn'.le]
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem mertens {x : ℝ} (hx : 1≤x) :
    log x-6 ≤ M x ∧ M x≤ log x+7/5 := by
  have hn := Nat.floor_pos.mpr hx
  have hp : 0<(⌊x⌋₊:ℝ) := by exact_mod_cast hn
  have hle := Nat.floor_le (by linarith : 0≤x)
  have ht : ((⌊x⌋₊):ℝ)+1≤2*(⌊x⌋₊:ℝ) := by
    have : (1:ℝ)≤⌊x⌋₊ := by exact_mod_cast (show 1≤⌊x⌋₊ from hn)
    linarith
  have hq := Real.log_le_log (by linarith : 0<x) ((Nat.lt_floor_add_one x).le.trans ht)
  rw [log_mul (by norm_num) hp.ne'] at hq
  have hh := mertens_nat hn
  rw [show M (⌊x⌋₊:ℝ)=M x by simp [M,ps]] at hh
  constructor
  · linarith [log_two_lt_d9]
  linarith [Real.log_le_log hp hle]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem tail_step {x y a : ℝ} (hx : 0<x) (hy : x≤y) (ha : a≤7/5*x) :
    14/5/y-a/y^2 ≤ 14/5/x-a/x^2 := by
  have hy' : 0<y := by linarith
  have hc : 0≤14/5*x*y-a*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (show 0≤x+y by linarith)]
  have hd := mul_nonneg (sub_nonneg.mpr hy) hc
  field_simp
  linarith only [hd]

theorem tail_weight_aux (E : Finset ℕ) (x : ℝ) (hx : 128≤x)
    (h : ∀ p ∈ E, p.Prime ∧ 128<p ∧ (p:ℝ)≤x) :
    (∑ p ∈ E, log (p:ℝ)/(p:ℝ)^2) + (14/5/x-(∑ p ∈ E, log (p:ℝ))/x^2) ≤ 14/5/128 := by
  induction E using Finset.strongInductionOn generalizing x with
  | _ E ih =>
    have hx' : 0<x := by linarith
    rcases E.eq_empty_or_nonempty with rfl|hne
    · simp only [sum_empty,zero_add,zero_div,sub_zero]
      gcongr
    let m := E.max' hne
    have hm : m∈E := E.max'_mem hne
    have hml : (128:ℝ) ≤ m := by exact_mod_cast (h m hm).2.1.le
    have hp : 0<(m:ℝ) := by linarith
    have hq := theta_bound hp.le E (by
      intro p he
      exact (in_ps hp.le).mpr ⟨(h p he).1,by exact_mod_cast E.le_max' p he⟩)
    have ht := tail_step hp (h m hm).2.2 hq
    have hs := ih (E.erase m) (erase_ssubset hm) m hml (by
      intro p he
      have h' := (mem_erase.mp he).2
      exact ⟨(h p h').1,(h p h').2.1,by exact_mod_cast E.le_max' p h'⟩)
    apply le_trans (add_le_add_right ht _)
    rw [← Finset.add_sum_erase E (fun p : ℕ ↦ log (p:ℝ)/(p:ℝ)^2) hm,
      ← Finset.add_sum_erase E (fun p : ℕ ↦ log (p:ℝ)) hm,add_div]
    linarith

theorem tail_weight {E : Finset ℕ} {x : ℝ} (hx : 128≤x)
    (h : ∀ p ∈ E, p.Prime ∧ 128<p ∧ (p:ℝ)≤x) :
    ∑ p ∈ E, log (p:ℝ)/(p:ℝ)^2 ≤ 14/5/128 := by
  have hp : 0<x := by linarith
  have hq := theta_bound hp.le E (by
    intro p he
    exact (in_ps hp.le).mpr ⟨(h p he).1,(h p he).2.2⟩)
  have hr : (∑ p ∈ E, log (p:ℝ))/x^2 ≤ 14/5/x := by
    apply le_trans (div_le_div_of_nonneg_right hq (sq_nonneg _))
    field_simp
    linarith
  linarith [tail_weight_aux E x hx h]
end TripleRoot

namespace TripleRoot
open Finset Real

noncomputable def inert (n : ℕ) (x : ℝ) := (ps x).filter (fun p ↦ 128<p ∧ R n p=0)
noncomputable def weightI (n : ℕ) (x : ℝ) := ∑ p ∈ inert n x, mwt p

theorem inert_spec {n p : ℕ} {x : ℝ} (hx : 0≤x) (h : p ∈ inert n x) :
    p.Prime ∧ 128<p ∧ (p:ℝ)≤x ∧ R n p=0 := by
  obtain ⟨hp,hl,hr⟩ := mem_filter.mp h
  obtain ⟨hp',hx'⟩ := (in_ps hx).mp hp
  exact ⟨hp',hl,hx',hr⟩

theorem val_error {p L S : ℕ} (hp : 128<p) (hl : 0<L) (hs : L≤129*S) :
    mwt p ≤ (((2*totalP p L S:ℕ):ℝ)*log p)/((L:ℝ)^2*S) +
      (21/10/(L:ℝ))*log p + 86*(log p/(p:ℝ)^2) := by
  have hs' : (L:ℝ)≤129*S := by exact_mod_cast hs
  have hl' : 0<(L:ℝ) := by exact_mod_cast hl
  have hS : 0<S := by omega
  have hp' : (128:ℝ)<p := by exact_mod_cast hp
  have h₁ : 2+1/(p:ℝ)≤21/10 := by
    have ht : 1/(p:ℝ)≤1/128 := by gcongr
    linarith
  have h₂ : 2*(L:ℝ)/(3*S*(p:ℝ)^2) ≤ 86/(p:ℝ)^2 := by
    field_simp
    linarith
  have hh := val_lower (show 0<p by omega) hl hS
  have he := ((add_le_add (add_le_add (le_refl ((2*totalP p L S:ℝ)/((L:ℝ)^2*S)))
    (div_le_div_of_nonneg_right h₁ hl'.le)) h₂))
  have hx := mul_le_mul_of_nonneg_right (hh.trans he) (log_natCast_nonneg p)
  unfold mwt
  push_cast
  rw [show log (p:ℝ)/p=1/(p:ℝ)*log p by ring]
  apply hx.trans
  exact le_of_eq (by ring)

theorem det_weight {n L S : ℕ} (hl : 128≤L) (hs : L≤129*S)
    (u v : Fin L → ℕ) (hd : 0<delta S n u v) :
    weightI n L ≤ log (delta S n u v:ℝ)/((L:ℝ)^2*S)+5 := by
  let E := inert n (L:ℝ)
  have h₁ : (128:ℝ)≤L := by exact_mod_cast hl
  have h₂ : 0<(L:ℝ) := by linarith
  have hp (p : ℕ) (h : p∈E) := inert_spec h₂.le h
  have hu := valuation_log (E:=E) (fun p ↦ 2*totalP p L S) hd
    (fun p h ↦ (hp p h).1)
    (fun p h ↦ delta_dvd (hp p h).1 (lt_trans (by decide) (hp p h).2.1)
      (hp p h).2.2.2 S u v)
  have hq := theta_bound h₂.le E (filter_subset ..)
  have ht := tail_weight (E:=E) h₁ (fun p h ↦
    ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1⟩)
  have hh := sum_le_sum (s:=E) (fun p h ↦ val_error (hp p h).2.1 (by omega) hs)
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← mul_sum,← mul_sum] at hh
  apply hh.trans
  have he := div_le_div_of_nonneg_right hu (by positivity : 0≤(L:ℝ)^2*S)
  have hv := mul_le_mul_of_nonneg_left hq (by positivity : 0≤(21:ℝ)/10/L)
  rw [show 21/10/(L:ℝ)*(7/5*L)=147/50 by field_simp;ring] at hv
  linarith only [he,hv,ht]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem low_error {y : ℝ} (hy : 65536≤y) : 4*log y/y ≤ 1/4 := by
  have hp : 0<y := by linarith
  have hs : 256≤√y := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have he := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at he
  rw [div_le_iff₀ hp]
  nlinarith [Real.sq_sqrt hp.le]

theorem large_inert {n L : ℕ} (hn : cutoff≤n) (hp : L.Prime) (hi : R n L=0)
    (h : 2^20*√(n:ℝ) ≤ L) :
    weightI n L ≤ (1/2+1/128)*log L + log (4*(n:ℝ))/4 + 6 := by
  let S := L/128
  let B := √(n:ℝ)
  let T := 2*√((L:ℝ)*B)
  have hn' : 1≤n := (show 1≤cutoff by decide).trans hn
  have hb : 1≤B := Real.one_le_sqrt.mpr (by exact_mod_cast hn')
  have hb' : 0<B := by linarith
  change 2^20*B≤L at h
  have hl : (65536:ℝ)≤L := by linarith
  have hl' : 65536≤L := by exact_mod_cast hl
  have hL : 0<(L:ℝ) := by linarith
  have hs : L≤129*S := by unfold S;omega
  have hs' : S≤L := Nat.div_le_self _ _
  have hs₀ : 0<S := by omega
  have hS : 0<(S:ℝ) := by exact_mod_cast hs₀
  have ht : 1≤T := by
    unfold T
    have hu := Real.one_le_sqrt.mpr (show 1≤(L:ℝ)*B by nlinarith)
    linarith
  obtain ⟨u,v,hu,hv,hinj,hz⟩ := choose_grid hb (by linarith : B≤L)
  have hd := delta_pos hp (by omega) hi hs' hs₀ u v hu hv hinj
  have hd' := delta_le hp.pos hs' u v ht (show B^2=(n:ℝ) from Real.sq_sqrt (by positivity)) hb'.le hz
  have hd'' := (Real.log_le_iff_le_exp (by exact_mod_cast hd : 0<(delta S n u v:ℝ))).mpr hd'
  have hw := det_weight (by omega) hs u v hd
  have hmain : weightI n L ≤ log T + (S:ℝ)/L*log L + 4*log L/L + 5 := by
    apply hw.trans
    gcongr
    apply (div_le_div_of_nonneg_right hd'' (by positivity : 0≤(L:ℝ)^2*S)).trans
    exact le_of_eq (by field_simp)
  have hsmax : (S:ℝ)/L ≤ 1/128 := by
    rw [div_le_div_iff₀ hL (by norm_num : (0:ℝ)<128),one_mul]
    exact_mod_cast (Nat.div_mul_le_self L 128)
  have ht' : log T ≤ log 2+log L/2+log (4*(n:ℝ))/4 := by
    unfold T
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity),
        Real.log_mul hL.ne' hb'.ne',show log B=log (n:ℝ)/2 from Real.log_sqrt (by positivity)]
    have he : log (n:ℝ)≤log (4*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    linarith
  linarith [Real.log_two_lt_d9,low_error hl,
    mul_le_mul_of_nonneg_right hsmax (log_natCast_nonneg L)]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem one_ramified {n p : ℕ} (hp : p.Prime) (hl : 2<p) (h : R n p=1) : p ∣ n := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (mods n p).card=1 from h)
  have hm : x ∈ mods n p := by rw [hx];simp
  obtain ⟨hx',he⟩ := in_mods.mp hm
  by_cases hzero : x=0
  · rw [hzero,zero_pow (by decide : 2≠0)] at he
    exact Nat.modEq_zero_iff_dvd.mp he.symm
  have ht : (p-x)^2 ≡ n [MOD p] := by
    refine Nat.ModEq.trans ?_ he
    rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hx'.le]
    exact ⟨2*(x:ℤ)-p,by ring⟩
  have hb : p-x ∈ mods n p := in_mods.mpr ⟨by omega,ht⟩
  rw [hx,mem_singleton] at hb
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  omega

noncomputable def chi (n p : ℕ) := ((R n p:ℝ)-1)*mwt p
noncomputable def Csum (n : ℕ) (x : ℝ) := ∑ p ∈ ps x, chi n p

theorem chi_ge {n p : ℕ} : -mwt p ≤ chi n p := by
  unfold chi
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (R n p)) (mwt_nonneg p)]

theorem chi_nn {n p : ℕ} (h : R n p ≠ 0) : 0≤chi n p := by
  have hr : (1:ℝ) ≤ R n p := by exact_mod_cast (show 1 ≤ R n p by omega)
  exact mul_nonneg (by linarith) (mwt_nonneg p)

theorem chi_err {n p : ℕ} (hp : p.Prime) :
    mwt p ≤ chi n p + 2*(if p≤128 then mwt p else 0) +
      2*(if 128<p ∧ R n p=0 then mwt p else 0) +
      (if p ∣ n then log (p:ℝ) else 0)/128 := by
  have hr : 0≤(if p ∣ n then log (p:ℝ) else 0) := by
    split
    · exact log_natCast_nonneg p
    exact le_rfl
  have hc := chi_ge (n:=n) (p:=p)
  by_cases hl : p≤128
  · rw [if_pos hl,if_neg (by omega : ¬(128<p ∧ R n p=0))]
    linarith
  rw [if_neg hl]
  by_cases h0 : R n p=0
  · rw [if_pos (show 128<p ∧ R n p=0 from ⟨by omega,h0⟩)]
    linarith
  rw [if_neg (show ¬(128<p ∧ R n p=0) by tauto)]
  by_cases h1 : R n p=1
  · rw [if_pos (one_ramified hp (by omega) h1)]
    have he : mwt p ≤ log (p:ℝ)/128 := div_le_div_of_nonneg_left
      (log_natCast_nonneg _) (by norm_num) (by exact_mod_cast (show 128≤p by omega))
    linarith [chi_nn h0]
  have he : (2:ℝ)≤ R n p := by exact_mod_cast (show 2≤ R n p by omega)
  unfold chi
  linarith [mul_le_mul_of_nonneg_right he (mwt_nonneg p)]

theorem Csum_lo {x : ℝ} (hx : 1≤x) {n : ℕ} (hn : 0<n) :
    M x ≤ Csum n x + 2*M 128 + 2*weightI n x + log (n:ℝ)/128 := by
  have hp (p : ℕ) (h : p∈ps x) := ((in_ps (by linarith : 0≤x)).mp h).1
  have hs := sum_le_sum (s:=ps x) (fun p h ↦ chi_err (n:=n) (hp p h))
  simp only [sum_add_distrib,←mul_sum,←sum_div,←sum_filter] at hs
  have hh : (∑ p ∈ (ps x).filter (·≤128), mwt p) ≤ M 128 := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ mwt_nonneg _)
    intro p h
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    exact (in_ps (by norm_num : (0:ℝ)≤128)).mpr ⟨hp p hm,by exact_mod_cast hl⟩
  have ht : ∑ p ∈ (ps x).filter (· ∣ n), log (p:ℝ) ≤ log (n:ℝ) := by
    simpa using valuation_log (E:=(ps x).filter (· ∣ n)) (fun _ ↦ 1) hn
      (fun p h ↦ hp p (mem_filter.mp h).1)
      (fun p h ↦ by rw [pow_one];exact (mem_filter.mp h).2)
  apply hs.trans
  unfold Csum weightI inert
  gcongr

theorem M128 : M 128 ≤ 63/10 := by
  have h := (mertens (show (1:ℝ)≤128 by norm_num)).2
  rw [show log 128=7*log 2 by rw [show (128:ℝ)=2^7 by norm_num, log_pow];norm_num] at h
  linarith [Real.log_two_lt_d9]
end TripleRoot

namespace TripleRoot
open Finset Real

theorem Csum_inert {n L : ℕ} (hn : cutoff≤n) (hp : L.Prime) (hi : R n L=0) :
    -log (L:ℝ)/64-65/128*log (4*(n:ℝ))-153/5 ≤ Csum n L := by
  have hn' : 0<n := (show 0<cutoff by decide).trans_le hn
  have hp' : (1:ℝ)≤L := by exact_mod_cast (show 1≤L from hp.pos)
  have ht := (log_root hn).1
  have hu : log (n:ℝ) ≤ log (4*(n:ℝ)) := log_le_log (by positivity) (by linarith)
  have hm := mertens hp'
  by_cases h : 2^20*√(n:ℝ)≤L
  · have he := large_inert hn hp hi h
    linarith [Csum_lo hp' hn',M128]
  have hs := log_le_log (by linarith : 0<(L:ℝ)) (le_of_not_ge h)
  rw [Real.log_mul (by norm_num) (by positivity),log_pow,Real.log_sqrt (by positivity)] at hs
  norm_num at hs
  have hc : -M L ≤ Csum n L := by
    rw [M,←sum_neg_distrib,Csum]
    exact sum_le_sum (fun p _ ↦ chi_ge)
  linarith [Real.log_two_lt_d9,log_natCast_nonneg L]

theorem Csum_all {n : ℕ} (hn : cutoff≤n) {x : ℝ} (hx : 1≤x) :
    -log x/64-65/128*log (4*(n:ℝ))-153/5 ≤ Csum n x := by
  let E := (ps x).filter (fun p ↦ R n p=0)
  have ht := (log_root hn).1
  have hx' : 0≤x := by linarith
  rcases E.eq_empty_or_nonempty with h|h
  · have he : 0≤Csum n x := sum_nonneg (fun p hp ↦ chi_nn (fun hz ↦
      (show p∉E by simp [h]) (mem_filter.mpr ⟨hp,hz⟩)))
    linarith [Real.log_nonneg hx]
  let L := E.max' h
  have hm : L∈E := E.max'_mem h
  obtain ⟨hp,hi⟩ := mem_filter.mp hm
  obtain ⟨hp',hl⟩ := (in_ps hx').mp hp
  have hl' : 0<(L:ℝ) := by exact_mod_cast hp'.pos
  have hsub : ps (L:ℝ) ⊆ ps x := by
    intro p he
    obtain ⟨hq,hp⟩ := (in_ps hl'.le).mp he
    exact (in_ps hx').mpr ⟨hq,hp.trans hl⟩
  have he : Csum n L ≤ Csum n x := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hn'
    apply chi_nn
    intro hz
    have hi' : p∈E := mem_filter.mpr ⟨hp,hz⟩
    exact hn' ((in_ps hl'.le).mpr ⟨((in_ps hx').mp hp).1,by exact_mod_cast E.le_max' p hi'⟩)
  linarith [Csum_inert hn hp' hi,log_le_log hl' hl]

theorem prime_profile : Profile := by
  intro n hn _ x hx
  have h : ∑ p ∈ ps x, base n p = M x + Csum n x := by
    rw [M,Csum,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold base chi mwt
    ring
  rw [h]
  linarith [Csum_all hn hx,(mertens hx).1,(log_root hn).1]

end TripleRoot

namespace TripleRoot
set_option maxHeartbeats 6000000 in
theorem q0 : sweep 1 15 2000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q1 : sweep 1 2000015 4000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q2 : sweep 1 4000015 6000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q3 : sweep 1 6000015 8000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q4 : sweep 1 8000015 10000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q5 : sweep 1 10000015 12000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q6 : sweep 1 12000015 14000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q7 : sweep 1 14000015 16000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q8 : sweep 1 16000015 18000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q9 : sweep 1 18000015 20000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q10 : sweep 1 20000015 22000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q11 : sweep 1 22000015 24000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q12 : sweep 1 24000015 26000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q13 : sweep 1 26000015 28000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q14 : sweep 1 28000015 30000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q15 : sweep 1 30000015 32000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q16 : sweep 1 32000015 34000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q17 : sweep 1 34000015 36000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q18 : sweep 1 36000015 38000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q19 : sweep 1 38000015 40000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q20 : sweep 1 40000015 42000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q21 : sweep 1 42000015 44000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q22 : sweep 1 44000015 46000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q23 : sweep 1 46000015 48000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q24 : sweep 1 48000015 50000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q25 : sweep 1 50000015 52000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q26 : sweep 1 52000015 54000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q27 : sweep 1 54000015 56000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q28 : sweep 1 56000015 58000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q29 : sweep 1 58000015 60000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q30 : sweep 1 60000015 62000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q31 : sweep 1 62000015 64000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q32 : sweep 1 64000015 66000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q33 : sweep 1 66000015 68000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q34 : sweep 1 68000015 70000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q35 : sweep 1 70000015 72000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q36 : sweep 1 72000015 74000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q37 : sweep 1 74000015 76000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q38 : sweep 1 76000015 78000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q39 : sweep 1 78000015 80000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q40 : sweep 1 80000015 82000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q41 : sweep 1 82000015 84000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q42 : sweep 1 84000015 86000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q43 : sweep 1 86000015 88000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q44 : sweep 1 88000015 90000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q45 : sweep 1 90000015 92000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q46 : sweep 1 92000015 94000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q47 : sweep 1 94000015 96000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q48 : sweep 1 96000015 98000015 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q49 : sweep 1 98000015 100000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q50 : sweepAll 1 2 := one_ok (stitch (stitch (stitch (stitch (stitch q0 (stitch q1 q2)) (stitch q3 (stitch q4 q5))) (stitch (stitch q6 (stitch q7 q8)) (stitch q9 (stitch q10 q11)))) (stitch (stitch (stitch q12 (stitch q13 q14)) (stitch q15 (stitch q16 q17))) (stitch (stitch q18 (stitch q19 q20)) (stitch (stitch q21 q22) (stitch q23 q24))))) (stitch (stitch (stitch (stitch q25 (stitch q26 q27)) (stitch q28 (stitch q29 q30))) (stitch (stitch q31 (stitch q32 q33)) (stitch q34 (stitch q35 q36)))) (stitch (stitch (stitch q37 (stitch q38 q39)) (stitch q40 (stitch q41 q42))) (stitch (stitch q43 (stitch q44 q45)) (stitch (stitch q46 q47) (stitch q48 q49))))))

set_option maxHeartbeats 6000000 in
theorem q51 : sweep 2 8 2000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q52 : sweep 2 2000008 4000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q53 : sweep 2 4000008 6000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q54 : sweep 2 6000008 8000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q55 : sweep 2 8000008 10000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q56 : sweep 2 10000008 12000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q57 : sweep 2 12000008 14000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q58 : sweep 2 14000008 16000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q59 : sweep 2 16000008 18000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q60 : sweep 2 18000008 20000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q61 : sweep 2 20000008 22000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q62 : sweep 2 22000008 24000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q63 : sweep 2 24000008 26000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q64 : sweep 2 26000008 28000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q65 : sweep 2 28000008 30000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q66 : sweep 2 30000008 32000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q67 : sweep 2 32000008 34000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q68 : sweep 2 34000008 36000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q69 : sweep 2 36000008 38000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q70 : sweep 2 38000008 40000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q71 : sweep 2 40000008 42000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q72 : sweep 2 42000008 44000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q73 : sweep 2 44000008 46000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q74 : sweep 2 46000008 48000008 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q75 : sweep 2 48000008 50000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q76 : sweepAll 2 3 := one_ok (stitch (stitch (stitch (stitch q51 (stitch q52 q53)) (stitch q54 (stitch q55 q56))) (stitch (stitch q57 (stitch q58 q59)) (stitch q60 (stitch q61 q62)))) (stitch (stitch (stitch q63 (stitch q64 q65)) (stitch q66 (stitch q67 q68))) (stitch (stitch q69 (stitch q70 q71)) (stitch (stitch q72 q73) (stitch q74 q75)))))

set_option maxHeartbeats 6000000 in
theorem q77 : sweep 3 5 2000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q78 : sweep 3 2000005 4000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q79 : sweep 3 4000005 6000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q80 : sweep 3 6000005 8000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q81 : sweep 3 8000005 10000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q82 : sweep 3 10000005 12000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q83 : sweep 3 12000005 14000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q84 : sweep 3 14000005 16000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q85 : sweep 3 16000005 18000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q86 : sweep 3 18000005 20000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q87 : sweep 3 20000005 22000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q88 : sweep 3 22000005 24000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q89 : sweep 3 24000005 26000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q90 : sweep 3 26000005 28000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q91 : sweep 3 28000005 30000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q92 : sweep 3 30000005 32000005 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q93 : sweep 3 32000005 33333334 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q94 : sweepAll 3 4 := one_ok (stitch (stitch (stitch (stitch q77 q78) (stitch q79 q80)) (stitch (stitch q81 q82) (stitch q83 q84))) (stitch (stitch (stitch q85 q86) (stitch q87 q88)) (stitch (stitch q89 q90) (stitch q91 (stitch q92 q93)))))

set_option maxHeartbeats 6000000 in
theorem q95 : sweep 4 4 2000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q96 : sweep 4 2000004 4000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q97 : sweep 4 4000004 6000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q98 : sweep 4 6000004 8000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q99 : sweep 4 8000004 10000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q100 : sweep 4 10000004 12000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q101 : sweep 4 12000004 14000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q102 : sweep 4 14000004 16000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q103 : sweep 4 16000004 18000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q104 : sweep 4 18000004 20000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q105 : sweep 4 20000004 22000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q106 : sweep 4 22000004 24000004 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q107 : sweep 4 24000004 25000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q108 : sweepAll 4 5 := one_ok (stitch (stitch (stitch q95 (stitch q96 q97)) (stitch q98 (stitch q99 q100))) (stitch (stitch q101 (stitch q102 q103)) (stitch (stitch q104 q105) (stitch q106 q107))))

set_option maxHeartbeats 6000000 in
theorem q109 : sweep 5 3 2000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q110 : sweep 5 2000003 4000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q111 : sweep 5 4000003 6000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q112 : sweep 5 6000003 8000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q113 : sweep 5 8000003 10000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q114 : sweep 5 10000003 12000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q115 : sweep 5 12000003 14000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q116 : sweep 5 14000003 16000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q117 : sweep 5 16000003 18000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q118 : sweep 5 18000003 20000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q119 : sweepAll 5 6 := one_ok (stitch (stitch (stitch q109 q110) (stitch q111 (stitch q112 q113))) (stitch (stitch q114 q115) (stitch q116 (stitch q117 q118))))

set_option maxHeartbeats 6000000 in
theorem q120 : sweep 6 3 2000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q121 : sweep 6 2000003 4000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q122 : sweep 6 4000003 6000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q123 : sweep 6 6000003 8000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q124 : sweep 6 8000003 10000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q125 : sweep 6 10000003 12000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q126 : sweep 6 12000003 14000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q127 : sweep 6 14000003 16000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q128 : sweep 6 16000003 16666667 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q129 : sweepAll 6 7 := one_ok (stitch (stitch (stitch q120 q121) (stitch q122 q123)) (stitch (stitch q124 q125) (stitch q126 (stitch q127 q128))))

set_option maxHeartbeats 6000000 in
theorem q130 : sweep 7 3 2000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q131 : sweep 7 2000003 4000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q132 : sweep 7 4000003 6000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q133 : sweep 7 6000003 8000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q134 : sweep 7 8000003 10000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q135 : sweep 7 10000003 12000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q136 : sweep 7 12000003 14000003 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q137 : sweep 7 14000003 14285715 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q138 : sweepAll 7 8 := one_ok (stitch (stitch (stitch q130 q131) (stitch q132 q133)) (stitch (stitch q134 q135) (stitch q136 q137)))

set_option maxHeartbeats 6000000 in
theorem q139 : sweep 8 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q140 : sweep 8 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q141 : sweep 8 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q142 : sweep 8 6000002 8000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q143 : sweep 8 8000002 10000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q144 : sweep 8 10000002 12000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q145 : sweep 8 12000002 12500001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q146 : sweepAll 8 9 := one_ok (stitch (stitch q139 (stitch q140 q141)) (stitch (stitch q142 q143) (stitch q144 q145)))

set_option maxHeartbeats 6000000 in
theorem q147 : sweep 9 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q148 : sweep 9 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q149 : sweep 9 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q150 : sweep 9 6000002 8000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q151 : sweep 9 8000002 10000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q152 : sweep 9 10000002 11111112 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q153 : sweepAll 9 10 := one_ok (stitch (stitch q147 (stitch q148 q149)) (stitch q150 (stitch q151 q152)))

set_option maxHeartbeats 6000000 in
theorem q154 : sweep 10 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q155 : sweep 10 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q156 : sweep 10 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q157 : sweep 10 6000002 8000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q158 : sweep 10 8000002 10000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q159 : sweepAll 10 11 := one_ok (stitch (stitch q154 q155) (stitch q156 (stitch q157 q158)))

set_option maxHeartbeats 6000000 in
theorem q160 : sweep 11 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q161 : sweep 11 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q162 : sweep 11 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q163 : sweep 11 6000002 8000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q164 : sweep 11 8000002 9090910 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q165 : sweepAll 11 12 := one_ok (stitch (stitch q160 q161) (stitch q162 (stitch q163 q164)))

set_option maxHeartbeats 6000000 in
theorem q166 : sweep 12 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q167 : sweep 12 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q168 : sweep 12 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q169 : sweep 12 6000002 8000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q170 : sweep 12 8000002 8333334 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q171 : sweepAll 12 13 := one_ok (stitch (stitch q166 q167) (stitch q168 (stitch q169 q170)))

set_option maxHeartbeats 6000000 in
theorem q172 : sweep 13 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q173 : sweep 13 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q174 : sweep 13 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q175 : sweep 13 6000002 7692308 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q176 : sweepAll 13 14 := one_ok (stitch (stitch q172 q173) (stitch q174 q175))

set_option maxHeartbeats 6000000 in
theorem q177 : sweep 14 2 2000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q178 : sweep 14 2000002 4000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q179 : sweep 14 4000002 6000002 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q180 : sweep 14 6000002 7142858 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q181 : sweepAll 14 15 := one_ok (stitch (stitch q177 q178) (stitch q179 q180))

set_option maxHeartbeats 6000000 in
theorem q182 : sweep 15 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q183 : sweep 15 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q184 : sweep 15 4000001 6000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q185 : sweep 15 6000001 6666667 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q186 : sweepAll 15 16 := one_ok (stitch (stitch q182 q183) (stitch q184 q185))

set_option maxHeartbeats 6000000 in
theorem q187 : sweep 16 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q188 : sweep 16 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q189 : sweep 16 4000001 6000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q190 : sweep 16 6000001 6250001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q191 : sweepAll 16 17 := one_ok (stitch (stitch q187 q188) (stitch q189 q190))

set_option maxHeartbeats 6000000 in
theorem q192 : sweep 17 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q193 : sweep 17 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q194 : sweep 17 4000001 5882354 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q195 : sweepAll 17 18 := one_ok (stitch q192 (stitch q193 q194))

set_option maxHeartbeats 6000000 in
theorem q196 : sweep 18 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q197 : sweep 18 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q198 : sweep 18 4000001 5555556 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q199 : sweepAll 18 19 := one_ok (stitch q196 (stitch q197 q198))

set_option maxHeartbeats 6000000 in
theorem q200 : sweep 19 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q201 : sweep 19 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q202 : sweep 19 4000001 5263158 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q203 : sweepAll 19 20 := one_ok (stitch q200 (stitch q201 q202))

set_option maxHeartbeats 6000000 in
theorem q204 : sweep 20 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q205 : sweep 20 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q206 : sweep 20 4000001 5000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q207 : sweepAll 20 21 := one_ok (stitch q204 (stitch q205 q206))

set_option maxHeartbeats 6000000 in
theorem q208 : sweep 21 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q209 : sweep 21 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q210 : sweep 21 4000001 4761905 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q211 : sweepAll 21 22 := one_ok (stitch q208 (stitch q209 q210))

set_option maxHeartbeats 6000000 in
theorem q212 : sweep 22 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q213 : sweep 22 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q214 : sweep 22 4000001 4545455 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q215 : sweepAll 22 23 := one_ok (stitch q212 (stitch q213 q214))

set_option maxHeartbeats 6000000 in
theorem q216 : sweep 23 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q217 : sweep 23 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q218 : sweep 23 4000001 4347827 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q219 : sweepAll 23 24 := one_ok (stitch q216 (stitch q217 q218))

set_option maxHeartbeats 6000000 in
theorem q220 : sweep 24 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q221 : sweep 24 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q222 : sweep 24 4000001 4166667 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q223 : sweepAll 24 25 := one_ok (stitch q220 (stitch q221 q222))

set_option maxHeartbeats 6000000 in
theorem q224 : sweep 25 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q225 : sweep 25 2000001 4000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q226 : sweepAll 25 26 := one_ok (stitch q224 q225)

set_option maxHeartbeats 6000000 in
theorem q227 : sweep 26 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q228 : sweep 26 2000001 3846154 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q229 : sweepAll 26 27 := one_ok (stitch q227 q228)

set_option maxHeartbeats 6000000 in
theorem q230 : sweep 27 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q231 : sweep 27 2000001 3703704 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q232 : sweepAll 27 28 := one_ok (stitch q230 q231)

set_option maxHeartbeats 6000000 in
theorem q233 : sweep 28 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q234 : sweep 28 2000001 3571429 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q235 : sweepAll 28 29 := one_ok (stitch q233 q234)

set_option maxHeartbeats 6000000 in
theorem q236 : sweep 29 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q237 : sweep 29 2000001 3448276 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q238 : sweepAll 29 30 := one_ok (stitch q236 q237)

set_option maxHeartbeats 6000000 in
theorem q239 : sweep 30 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q240 : sweep 30 2000001 3333334 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q241 : sweepAll 30 31 := one_ok (stitch q239 q240)

set_option maxHeartbeats 6000000 in
theorem q242 : sweep 31 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q243 : sweep 31 2000001 3225807 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q244 : sweepAll 31 32 := one_ok (stitch q242 q243)

set_option maxHeartbeats 6000000 in
theorem q245 : sweep 32 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q246 : sweep 32 2000001 3125001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q247 : sweepAll 32 33 := one_ok (stitch q245 q246)

set_option maxHeartbeats 6000000 in
theorem q248 : sweep 33 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q249 : sweep 33 2000001 3030304 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q250 : sweepAll 33 34 := one_ok (stitch q248 q249)

set_option maxHeartbeats 6000000 in
theorem q251 : sweep 34 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q252 : sweep 34 2000001 2941177 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q253 : sweepAll 34 35 := one_ok (stitch q251 q252)

set_option maxHeartbeats 6000000 in
theorem q254 : sweep 35 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q255 : sweep 35 2000001 2857143 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q256 : sweepAll 35 36 := one_ok (stitch q254 q255)

set_option maxHeartbeats 6000000 in
theorem q257 : sweep 36 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q258 : sweep 36 2000001 2777778 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q259 : sweepAll 36 37 := one_ok (stitch q257 q258)

set_option maxHeartbeats 6000000 in
theorem q260 : sweep 37 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q261 : sweep 37 2000001 2702703 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q262 : sweepAll 37 38 := one_ok (stitch q260 q261)

set_option maxHeartbeats 6000000 in
theorem q263 : sweep 38 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q264 : sweep 38 2000001 2631579 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q265 : sweepAll 38 39 := one_ok (stitch q263 q264)

set_option maxHeartbeats 6000000 in
theorem q266 : sweep 39 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q267 : sweep 39 2000001 2564103 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q268 : sweepAll 39 40 := one_ok (stitch q266 q267)

set_option maxHeartbeats 6000000 in
theorem q269 : sweep 40 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q270 : sweep 40 2000001 2500001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q271 : sweepAll 40 41 := one_ok (stitch q269 q270)

set_option maxHeartbeats 6000000 in
theorem q272 : sweep 41 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q273 : sweep 41 2000001 2439025 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q274 : sweepAll 41 42 := one_ok (stitch q272 q273)

set_option maxHeartbeats 6000000 in
theorem q275 : sweep 42 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q276 : sweep 42 2000001 2380953 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q277 : sweepAll 42 43 := one_ok (stitch q275 q276)

set_option maxHeartbeats 6000000 in
theorem q278 : sweep 43 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q279 : sweep 43 2000001 2325582 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q280 : sweepAll 43 44 := one_ok (stitch q278 q279)

set_option maxHeartbeats 6000000 in
theorem q281 : sweep 44 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q282 : sweep 44 2000001 2272728 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q283 : sweepAll 44 45 := one_ok (stitch q281 q282)

set_option maxHeartbeats 6000000 in
theorem q284 : sweep 45 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q285 : sweep 45 2000001 2222223 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q286 : sweepAll 45 46 := one_ok (stitch q284 q285)

set_option maxHeartbeats 6000000 in
theorem q287 : sweep 46 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q288 : sweep 46 2000001 2173914 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q289 : sweepAll 46 47 := one_ok (stitch q287 q288)

set_option maxHeartbeats 6000000 in
theorem q290 : sweep 47 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q291 : sweep 47 2000001 2127660 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q292 : sweepAll 47 48 := one_ok (stitch q290 q291)

set_option maxHeartbeats 6000000 in
theorem q293 : sweep 48 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q294 : sweep 48 2000001 2083334 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q295 : sweepAll 48 49 := one_ok (stitch q293 q294)

set_option maxHeartbeats 6000000 in
theorem q296 : sweep 49 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q297 : sweep 49 2000001 2040817 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q298 : sweepAll 49 50 := one_ok (stitch q296 q297)

set_option maxHeartbeats 6000000 in
theorem q299 : sweep 50 1 2000001 := segment_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q300 : sweepAll 50 51 := one_ok q299

set_option maxHeartbeats 6000000 in
theorem q301 : sweepAll 51 52 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q302 : sweepAll 52 53 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q303 : sweepAll 53 54 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q304 : sweepAll 54 55 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q305 : sweepAll 55 56 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q306 : sweepAll 56 57 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q307 : sweepAll 57 58 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q308 : sweepAll 58 59 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q309 : sweepAll 59 60 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q310 : sweepAll 60 61 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q311 : sweepAll 61 62 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q312 : sweepAll 62 63 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q313 : sweepAll 63 64 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q314 : sweepAll 64 65 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q315 : sweepAll 65 66 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q316 : sweepAll 66 67 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q317 : sweepAll 67 68 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q318 : sweepAll 68 69 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q319 : sweepAll 69 70 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q320 : sweepAll 70 71 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q321 : sweepAll 71 72 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q322 : sweepAll 72 73 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q323 : sweepAll 73 74 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q324 : sweepAll 74 75 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q325 : sweepAll 75 76 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q326 : sweepAll 76 77 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q327 : sweepAll 77 78 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q328 : sweepAll 78 79 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q329 : sweepAll 79 80 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q330 : sweepAll 80 81 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q331 : sweepAll 81 82 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q332 : sweepAll 82 83 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q333 : sweepAll 83 84 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q334 : sweepAll 84 85 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q335 : sweepAll 85 86 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q336 : sweepAll 86 87 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q337 : sweepAll 87 88 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q338 : sweepAll 88 89 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q339 : sweepAll 89 90 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q340 : sweepAll 90 92 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q341 : sweepAll 92 94 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q342 : sweepAll 94 96 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q343 : sweepAll 96 98 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q344 : sweepAll 98 100 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q345 : sweepAll 100 102 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q346 : sweepAll 102 104 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q347 : sweepAll 104 106 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q348 : sweepAll 106 108 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q349 : sweepAll 108 110 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q350 : sweepAll 110 112 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q351 : sweepAll 112 114 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q352 : sweepAll 114 116 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q353 : sweepAll 116 118 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q354 : sweepAll 118 120 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q355 : sweepAll 120 122 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q356 : sweepAll 122 124 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q357 : sweepAll 124 126 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q358 : sweepAll 126 128 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q359 : sweepAll 128 130 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q360 : sweepAll 130 132 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q361 : sweepAll 132 134 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q362 : sweepAll 134 136 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q363 : sweepAll 136 139 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q364 : sweepAll 139 142 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q365 : sweepAll 142 145 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q366 : sweepAll 145 148 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q367 : sweepAll 148 151 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q368 : sweepAll 151 154 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q369 : sweepAll 154 157 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q370 : sweepAll 157 160 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q371 : sweepAll 160 163 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q372 : sweepAll 163 166 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q373 : sweepAll 166 169 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q374 : sweepAll 169 172 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q375 : sweepAll 172 175 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q376 : sweepAll 175 178 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q377 : sweepAll 178 181 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q378 : sweepAll 181 185 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q379 : sweepAll 185 189 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q380 : sweepAll 189 193 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q381 : sweepAll 193 197 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q382 : sweepAll 197 201 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q383 : sweepAll 201 205 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q384 : sweepAll 205 209 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q385 : sweepAll 209 213 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q386 : sweepAll 213 217 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q387 : sweepAll 217 221 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q388 : sweepAll 221 225 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q389 : sweepAll 225 230 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q390 : sweepAll 230 235 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q391 : sweepAll 235 240 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q392 : sweepAll 240 245 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q393 : sweepAll 245 250 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q394 : sweepAll 250 255 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q395 : sweepAll 255 260 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q396 : sweepAll 260 265 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q397 : sweepAll 265 270 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q398 : sweepAll 270 276 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q399 : sweepAll 276 282 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q400 : sweepAll 282 288 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q401 : sweepAll 288 294 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q402 : sweepAll 294 300 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q403 : sweepAll 300 306 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q404 : sweepAll 306 312 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q405 : sweepAll 312 318 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q406 : sweepAll 318 325 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q407 : sweepAll 325 332 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q408 : sweepAll 332 339 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q409 : sweepAll 339 346 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q410 : sweepAll 346 353 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q411 : sweepAll 353 360 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q412 : sweepAll 360 368 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q413 : sweepAll 368 376 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q414 : sweepAll 376 384 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q415 : sweepAll 384 392 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q416 : sweepAll 392 400 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q417 : sweepAll 400 408 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q418 : sweepAll 408 417 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q419 : sweepAll 417 426 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q420 : sweepAll 426 435 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q421 : sweepAll 435 444 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q422 : sweepAll 444 453 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q423 : sweepAll 453 463 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q424 : sweepAll 463 473 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q425 : sweepAll 473 483 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q426 : sweepAll 483 493 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q427 : sweepAll 493 503 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q428 : sweepAll 503 514 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q429 : sweepAll 514 525 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q430 : sweepAll 525 536 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q431 : sweepAll 536 547 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q432 : sweepAll 547 559 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q433 : sweepAll 559 571 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q434 : sweepAll 571 583 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q435 : sweepAll 583 595 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q436 : sweepAll 595 608 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q437 : sweepAll 608 621 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q438 : sweepAll 621 634 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q439 : sweepAll 634 648 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q440 : sweepAll 648 662 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q441 : sweepAll 662 676 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q442 : sweepAll 676 691 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q443 : sweepAll 691 706 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q444 : sweepAll 706 721 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q445 : sweepAll 721 737 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q446 : sweepAll 737 753 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q447 : sweepAll 753 769 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q448 : sweepAll 769 786 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q449 : sweepAll 786 803 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q450 : sweepAll 803 820 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q451 : sweepAll 820 838 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q452 : sweepAll 838 856 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q453 : sweepAll 856 875 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q454 : sweepAll 875 894 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q455 : sweepAll 894 913 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q456 : sweepAll 913 933 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q457 : sweepAll 933 953 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q458 : sweepAll 953 974 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q459 : sweepAll 974 995 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q460 : sweepAll 995 1017 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q461 : sweepAll 1017 1039 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q462 : sweepAll 1039 1062 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q463 : sweepAll 1062 1085 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q464 : sweepAll 1085 1109 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q465 : sweepAll 1109 1133 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q466 : sweepAll 1133 1158 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q467 : sweepAll 1158 1183 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q468 : sweepAll 1183 1209 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q469 : sweepAll 1209 1235 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q470 : sweepAll 1235 1262 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q471 : sweepAll 1262 1290 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q472 : sweepAll 1290 1318 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q473 : sweepAll 1318 1346 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q474 : sweepAll 1346 1374 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q475 : sweepAll 1374 1402 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q476 : sweepAll 1402 1430 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q477 : sweepAll 1430 1458 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q478 : sweepAll 1458 1486 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q479 : sweepAll 1486 1514 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q480 : sweepAll 1514 1542 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q481 : sweepAll 1542 1570 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q482 : sweepAll 1570 1598 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q483 : sweepAll 1598 1626 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q484 : sweepAll 1626 1654 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q485 : sweepAll 1654 1682 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q486 : sweepAll 1682 1710 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q487 : sweepAll 1710 1738 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q488 : sweepAll 1738 1766 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q489 : sweepAll 1766 1794 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q490 : sweepAll 1794 1822 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q491 : sweepAll 1822 1850 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q492 : sweepAll 1850 1878 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q493 : sweepAll 1878 1906 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q494 : sweepAll 1906 1934 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q495 : sweepAll 1934 1962 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q496 : sweepAll 1962 1990 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q497 : sweepAll 1990 2018 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q498 : sweepAll 2018 2046 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q499 : sweepAll 2046 2074 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q500 : sweepAll 2074 2102 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q501 : sweepAll 2102 2130 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q502 : sweepAll 2130 2158 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q503 : sweepAll 2158 2186 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q504 : sweepAll 2186 2214 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q505 : sweepAll 2214 2242 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q506 : sweepAll 2242 2270 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q507 : sweepAll 2270 2298 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q508 : sweepAll 2298 2326 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q509 : sweepAll 2326 2354 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q510 : sweepAll 2354 2382 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q511 : sweepAll 2382 2410 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q512 : sweepAll 2410 2438 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q513 : sweepAll 2438 2466 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q514 : sweepAll 2466 2494 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q515 : sweepAll 2494 2522 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q516 : sweepAll 2522 2550 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q517 : sweepAll 2550 2578 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q518 : sweepAll 2578 2606 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q519 : sweepAll 2606 2634 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q520 : sweepAll 2634 2662 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q521 : sweepAll 2662 2690 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q522 : sweepAll 2690 2718 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q523 : sweepAll 2718 2746 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q524 : sweepAll 2746 2774 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q525 : sweepAll 2774 2802 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q526 : sweepAll 2802 2830 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q527 : sweepAll 2830 2858 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q528 : sweepAll 2858 2886 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q529 : sweepAll 2886 2914 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q530 : sweepAll 2914 2942 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q531 : sweepAll 2942 2970 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q532 : sweepAll 2970 2998 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q533 : sweepAll 2998 3026 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q534 : sweepAll 3026 3054 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q535 : sweepAll 3054 3082 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q536 : sweepAll 3082 3110 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q537 : sweepAll 3110 3138 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q538 : sweepAll 3138 3166 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q539 : sweepAll 3166 3194 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q540 : sweepAll 3194 3222 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q541 : sweepAll 3222 3250 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q542 : sweepAll 3250 3278 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q543 : sweepAll 3278 3306 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q544 : sweepAll 3306 3334 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q545 : sweepAll 3334 3362 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q546 : sweepAll 3362 3390 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q547 : sweepAll 3390 3418 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q548 : sweepAll 3418 3446 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q549 : sweepAll 3446 3474 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q550 : sweepAll 3474 3502 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q551 : sweepAll 3502 3530 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q552 : sweepAll 3530 3558 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q553 : sweepAll 3558 3586 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q554 : sweepAll 3586 3614 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q555 : sweepAll 3614 3642 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q556 : sweepAll 3642 3670 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q557 : sweepAll 3670 3698 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q558 : sweepAll 3698 3726 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q559 : sweepAll 3726 3754 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q560 : sweepAll 3754 3782 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q561 : sweepAll 3782 3810 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q562 : sweepAll 3810 3838 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q563 : sweepAll 3838 3866 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q564 : sweepAll 3866 3894 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q565 : sweepAll 3894 3922 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q566 : sweepAll 3922 3950 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q567 : sweepAll 3950 3978 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q568 : sweepAll 3978 4006 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q569 : sweepAll 4006 4034 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q570 : sweepAll 4034 4062 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q571 : sweepAll 4062 4090 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q572 : sweepAll 4090 4118 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q573 : sweepAll 4118 4146 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q574 : sweepAll 4146 4174 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q575 : sweepAll 4174 4202 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q576 : sweepAll 4202 4230 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q577 : sweepAll 4230 4258 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q578 : sweepAll 4258 4286 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q579 : sweepAll 4286 4314 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q580 : sweepAll 4314 4342 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q581 : sweepAll 4342 4370 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q582 : sweepAll 4370 4398 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q583 : sweepAll 4398 4426 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q584 : sweepAll 4426 4454 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q585 : sweepAll 4454 4482 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q586 : sweepAll 4482 4510 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q587 : sweepAll 4510 4538 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q588 : sweepAll 4538 4566 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q589 : sweepAll 4566 4594 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q590 : sweepAll 4594 4622 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q591 : sweepAll 4622 4650 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q592 : sweepAll 4650 4678 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q593 : sweepAll 4678 4706 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q594 : sweepAll 4706 4734 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q595 : sweepAll 4734 4762 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q596 : sweepAll 4762 4790 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q597 : sweepAll 4790 4818 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q598 : sweepAll 4818 4846 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q599 : sweepAll 4846 4874 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q600 : sweepAll 4874 4902 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q601 : sweepAll 4902 4930 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q602 : sweepAll 4930 4958 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q603 : sweepAll 4958 4986 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q604 : sweepAll 4986 5014 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q605 : sweepAll 5014 5042 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q606 : sweepAll 5042 5070 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q607 : sweepAll 5070 5098 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q608 : sweepAll 5098 5126 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q609 : sweepAll 5126 5154 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q610 : sweepAll 5154 5182 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q611 : sweepAll 5182 5210 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q612 : sweepAll 5210 5238 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q613 : sweepAll 5238 5266 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q614 : sweepAll 5266 5294 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q615 : sweepAll 5294 5322 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q616 : sweepAll 5322 5350 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q617 : sweepAll 5350 5378 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q618 : sweepAll 5378 5406 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q619 : sweepAll 5406 5434 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q620 : sweepAll 5434 5462 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q621 : sweepAll 5462 5490 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q622 : sweepAll 5490 5518 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q623 : sweepAll 5518 5546 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q624 : sweepAll 5546 5574 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q625 : sweepAll 5574 5602 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q626 : sweepAll 5602 5630 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q627 : sweepAll 5630 5658 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q628 : sweepAll 5658 5686 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q629 : sweepAll 5686 5714 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q630 : sweepAll 5714 5742 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q631 : sweepAll 5742 5770 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q632 : sweepAll 5770 5798 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q633 : sweepAll 5798 5826 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q634 : sweepAll 5826 5854 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q635 : sweepAll 5854 5882 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q636 : sweepAll 5882 5910 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q637 : sweepAll 5910 5938 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q638 : sweepAll 5938 5966 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q639 : sweepAll 5966 5994 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q640 : sweepAll 5994 6022 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q641 : sweepAll 6022 6050 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q642 : sweepAll 6050 6078 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q643 : sweepAll 6078 6106 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q644 : sweepAll 6106 6134 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q645 : sweepAll 6134 6162 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q646 : sweepAll 6162 6190 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q647 : sweepAll 6190 6218 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q648 : sweepAll 6218 6246 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q649 : sweepAll 6246 6274 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q650 : sweepAll 6274 6302 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q651 : sweepAll 6302 6330 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q652 : sweepAll 6330 6358 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q653 : sweepAll 6358 6386 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q654 : sweepAll 6386 6414 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q655 : sweepAll 6414 6442 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q656 : sweepAll 6442 6470 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q657 : sweepAll 6470 6498 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q658 : sweepAll 6498 6526 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q659 : sweepAll 6526 6554 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q660 : sweepAll 6554 6582 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q661 : sweepAll 6582 6610 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q662 : sweepAll 6610 6638 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q663 : sweepAll 6638 6666 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q664 : sweepAll 6666 6694 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q665 : sweepAll 6694 6722 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q666 : sweepAll 6722 6750 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q667 : sweepAll 6750 6778 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q668 : sweepAll 6778 6806 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q669 : sweepAll 6806 6834 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q670 : sweepAll 6834 6862 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q671 : sweepAll 6862 6890 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q672 : sweepAll 6890 6918 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q673 : sweepAll 6918 6946 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q674 : sweepAll 6946 6974 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q675 : sweepAll 6974 7002 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q676 : sweepAll 7002 7030 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q677 : sweepAll 7030 7058 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q678 : sweepAll 7058 7086 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q679 : sweepAll 7086 7114 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q680 : sweepAll 7114 7142 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q681 : sweepAll 7142 7170 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q682 : sweepAll 7170 7198 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q683 : sweepAll 7198 7226 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q684 : sweepAll 7226 7254 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q685 : sweepAll 7254 7282 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q686 : sweepAll 7282 7310 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q687 : sweepAll 7310 7338 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q688 : sweepAll 7338 7366 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q689 : sweepAll 7366 7394 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q690 : sweepAll 7394 7422 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q691 : sweepAll 7422 7450 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q692 : sweepAll 7450 7478 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q693 : sweepAll 7478 7506 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q694 : sweepAll 7506 7534 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q695 : sweepAll 7534 7562 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q696 : sweepAll 7562 7590 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q697 : sweepAll 7590 7618 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q698 : sweepAll 7618 7646 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q699 : sweepAll 7646 7674 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q700 : sweepAll 7674 7702 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q701 : sweepAll 7702 7730 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q702 : sweepAll 7730 7758 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q703 : sweepAll 7758 7786 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q704 : sweepAll 7786 7814 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q705 : sweepAll 7814 7842 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q706 : sweepAll 7842 7870 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q707 : sweepAll 7870 7898 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q708 : sweepAll 7898 7926 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q709 : sweepAll 7926 7954 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q710 : sweepAll 7954 7982 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q711 : sweepAll 7982 8010 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q712 : sweepAll 8010 8038 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q713 : sweepAll 8038 8066 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q714 : sweepAll 8066 8094 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q715 : sweepAll 8094 8122 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q716 : sweepAll 8122 8150 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q717 : sweepAll 8150 8178 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q718 : sweepAll 8178 8206 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q719 : sweepAll 8206 8234 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q720 : sweepAll 8234 8262 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q721 : sweepAll 8262 8290 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q722 : sweepAll 8290 8318 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q723 : sweepAll 8318 8346 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q724 : sweepAll 8346 8374 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q725 : sweepAll 8374 8402 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q726 : sweepAll 8402 8430 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q727 : sweepAll 8430 8458 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q728 : sweepAll 8458 8486 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q729 : sweepAll 8486 8514 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q730 : sweepAll 8514 8542 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q731 : sweepAll 8542 8570 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q732 : sweepAll 8570 8598 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q733 : sweepAll 8598 8626 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q734 : sweepAll 8626 8654 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q735 : sweepAll 8654 8682 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q736 : sweepAll 8682 8710 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q737 : sweepAll 8710 8738 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q738 : sweepAll 8738 8766 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q739 : sweepAll 8766 8794 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q740 : sweepAll 8794 8822 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q741 : sweepAll 8822 8850 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q742 : sweepAll 8850 8878 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q743 : sweepAll 8878 8906 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q744 : sweepAll 8906 8934 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q745 : sweepAll 8934 8962 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q746 : sweepAll 8962 8990 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q747 : sweepAll 8990 9018 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q748 : sweepAll 9018 9046 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q749 : sweepAll 9046 9074 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q750 : sweepAll 9074 9102 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q751 : sweepAll 9102 9130 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q752 : sweepAll 9130 9158 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q753 : sweepAll 9158 9186 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q754 : sweepAll 9186 9214 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q755 : sweepAll 9214 9242 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q756 : sweepAll 9242 9270 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q757 : sweepAll 9270 9298 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q758 : sweepAll 9298 9326 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q759 : sweepAll 9326 9354 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q760 : sweepAll 9354 9382 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q761 : sweepAll 9382 9410 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q762 : sweepAll 9410 9438 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q763 : sweepAll 9438 9466 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q764 : sweepAll 9466 9494 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q765 : sweepAll 9494 9522 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q766 : sweepAll 9522 9550 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q767 : sweepAll 9550 9578 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q768 : sweepAll 9578 9606 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q769 : sweepAll 9606 9634 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q770 : sweepAll 9634 9662 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q771 : sweepAll 9662 9690 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q772 : sweepAll 9690 9718 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q773 : sweepAll 9718 9746 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q774 : sweepAll 9746 9774 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q775 : sweepAll 9774 9802 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q776 : sweepAll 9802 9830 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q777 : sweepAll 9830 9858 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q778 : sweepAll 9858 9886 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q779 : sweepAll 9886 9914 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q780 : sweepAll 9914 9942 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q781 : sweepAll 9942 9970 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q782 : sweepAll 9970 9998 := batch_ok (by decide +kernel)

set_option maxHeartbeats 6000000 in
theorem q783 : sweepAll 9998 10001 := batch_ok (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem finite_sweep : sweepAll 1 10001 :=
  (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q50 q76) (combine_ok q94 q108)) (combine_ok (combine_ok q119 q129) (combine_ok q138 q146))) (combine_ok (combine_ok (combine_ok q153 q159) (combine_ok q165 q171)) (combine_ok (combine_ok q176 q181) (combine_ok q186 q191)))) (combine_ok (combine_ok (combine_ok (combine_ok q195 q199) (combine_ok q203 q207)) (combine_ok (combine_ok q211 q215) (combine_ok q219 q223))) (combine_ok (combine_ok (combine_ok q226 q229) (combine_ok q232 q235)) (combine_ok (combine_ok q238 q241) (combine_ok q244 (combine_ok q247 q250)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q253 q256) (combine_ok q259 q262)) (combine_ok (combine_ok q265 q268) (combine_ok q271 q274))) (combine_ok (combine_ok (combine_ok q277 q280) (combine_ok q283 q286)) (combine_ok (combine_ok q289 q292) (combine_ok q295 q298)))) (combine_ok (combine_ok (combine_ok (combine_ok q300 q301) (combine_ok q302 q303)) (combine_ok (combine_ok q304 q305) (combine_ok q306 q307))) (combine_ok (combine_ok (combine_ok q308 q309) (combine_ok q310 q311)) (combine_ok (combine_ok q312 q313) (combine_ok q314 (combine_ok q315 q316))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q317 q318) (combine_ok q319 q320)) (combine_ok (combine_ok q321 q322) (combine_ok q323 q324))) (combine_ok (combine_ok (combine_ok q325 q326) (combine_ok q327 q328)) (combine_ok (combine_ok q329 q330) (combine_ok q331 q332)))) (combine_ok (combine_ok (combine_ok (combine_ok q333 q334) (combine_ok q335 q336)) (combine_ok (combine_ok q337 q338) (combine_ok q339 q340))) (combine_ok (combine_ok (combine_ok q341 q342) (combine_ok q343 q344)) (combine_ok (combine_ok q345 q346) (combine_ok q347 (combine_ok q348 q349)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q350 q351) (combine_ok q352 q353)) (combine_ok (combine_ok q354 q355) (combine_ok q356 q357))) (combine_ok (combine_ok (combine_ok q358 q359) (combine_ok q360 q361)) (combine_ok (combine_ok q362 q363) (combine_ok q364 (combine_ok q365 q366))))) (combine_ok (combine_ok (combine_ok (combine_ok q367 q368) (combine_ok q369 q370)) (combine_ok (combine_ok q371 q372) (combine_ok q373 q374))) (combine_ok (combine_ok (combine_ok q375 q376) (combine_ok q377 q378)) (combine_ok (combine_ok q379 q380) (combine_ok q381 (combine_ok q382 q383)))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q384 q385) (combine_ok q386 q387)) (combine_ok (combine_ok q388 q389) (combine_ok q390 q391))) (combine_ok (combine_ok (combine_ok q392 q393) (combine_ok q394 q395)) (combine_ok (combine_ok q396 q397) (combine_ok q398 q399)))) (combine_ok (combine_ok (combine_ok (combine_ok q400 q401) (combine_ok q402 q403)) (combine_ok (combine_ok q404 q405) (combine_ok q406 q407))) (combine_ok (combine_ok (combine_ok q408 q409) (combine_ok q410 q411)) (combine_ok (combine_ok q412 q413) (combine_ok q414 (combine_ok q415 q416)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q417 q418) (combine_ok q419 q420)) (combine_ok (combine_ok q421 q422) (combine_ok q423 q424))) (combine_ok (combine_ok (combine_ok q425 q426) (combine_ok q427 q428)) (combine_ok (combine_ok q429 q430) (combine_ok q431 q432)))) (combine_ok (combine_ok (combine_ok (combine_ok q433 q434) (combine_ok q435 q436)) (combine_ok (combine_ok q437 q438) (combine_ok q439 q440))) (combine_ok (combine_ok (combine_ok q441 q442) (combine_ok q443 q444)) (combine_ok (combine_ok q445 q446) (combine_ok q447 (combine_ok q448 q449))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q450 q451) (combine_ok q452 q453)) (combine_ok (combine_ok q454 q455) (combine_ok q456 q457))) (combine_ok (combine_ok (combine_ok q458 q459) (combine_ok q460 q461)) (combine_ok (combine_ok q462 q463) (combine_ok q464 q465)))) (combine_ok (combine_ok (combine_ok (combine_ok q466 q467) (combine_ok q468 q469)) (combine_ok (combine_ok q470 q471) (combine_ok q472 q473))) (combine_ok (combine_ok (combine_ok q474 q475) (combine_ok q476 q477)) (combine_ok (combine_ok q478 q479) (combine_ok q480 (combine_ok q481 q482)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q483 q484) (combine_ok q485 q486)) (combine_ok (combine_ok q487 q488) (combine_ok q489 q490))) (combine_ok (combine_ok (combine_ok q491 q492) (combine_ok q493 q494)) (combine_ok (combine_ok q495 q496) (combine_ok q497 (combine_ok q498 q499))))) (combine_ok (combine_ok (combine_ok (combine_ok q500 q501) (combine_ok q502 q503)) (combine_ok (combine_ok q504 q505) (combine_ok q506 q507))) (combine_ok (combine_ok (combine_ok q508 q509) (combine_ok q510 q511)) (combine_ok (combine_ok q512 q513) (combine_ok q514 (combine_ok q515 q516))))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q517 q518) (combine_ok q519 q520)) (combine_ok (combine_ok q521 q522) (combine_ok q523 q524))) (combine_ok (combine_ok (combine_ok q525 q526) (combine_ok q527 q528)) (combine_ok (combine_ok q529 q530) (combine_ok q531 q532)))) (combine_ok (combine_ok (combine_ok (combine_ok q533 q534) (combine_ok q535 q536)) (combine_ok (combine_ok q537 q538) (combine_ok q539 q540))) (combine_ok (combine_ok (combine_ok q541 q542) (combine_ok q543 q544)) (combine_ok (combine_ok q545 q546) (combine_ok q547 (combine_ok q548 q549)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q550 q551) (combine_ok q552 q553)) (combine_ok (combine_ok q554 q555) (combine_ok q556 q557))) (combine_ok (combine_ok (combine_ok q558 q559) (combine_ok q560 q561)) (combine_ok (combine_ok q562 q563) (combine_ok q564 q565)))) (combine_ok (combine_ok (combine_ok (combine_ok q566 q567) (combine_ok q568 q569)) (combine_ok (combine_ok q570 q571) (combine_ok q572 q573))) (combine_ok (combine_ok (combine_ok q574 q575) (combine_ok q576 q577)) (combine_ok (combine_ok q578 q579) (combine_ok q580 (combine_ok q581 q582))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q583 q584) (combine_ok q585 q586)) (combine_ok (combine_ok q587 q588) (combine_ok q589 q590))) (combine_ok (combine_ok (combine_ok q591 q592) (combine_ok q593 q594)) (combine_ok (combine_ok q595 q596) (combine_ok q597 q598)))) (combine_ok (combine_ok (combine_ok (combine_ok q599 q600) (combine_ok q601 q602)) (combine_ok (combine_ok q603 q604) (combine_ok q605 q606))) (combine_ok (combine_ok (combine_ok q607 q608) (combine_ok q609 q610)) (combine_ok (combine_ok q611 q612) (combine_ok q613 (combine_ok q614 q615)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q616 q617) (combine_ok q618 q619)) (combine_ok (combine_ok q620 q621) (combine_ok q622 q623))) (combine_ok (combine_ok (combine_ok q624 q625) (combine_ok q626 q627)) (combine_ok (combine_ok q628 q629) (combine_ok q630 (combine_ok q631 q632))))) (combine_ok (combine_ok (combine_ok (combine_ok q633 q634) (combine_ok q635 q636)) (combine_ok (combine_ok q637 q638) (combine_ok q639 q640))) (combine_ok (combine_ok (combine_ok q641 q642) (combine_ok q643 q644)) (combine_ok (combine_ok q645 q646) (combine_ok q647 (combine_ok q648 q649)))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q650 q651) (combine_ok q652 q653)) (combine_ok (combine_ok q654 q655) (combine_ok q656 q657))) (combine_ok (combine_ok (combine_ok q658 q659) (combine_ok q660 q661)) (combine_ok (combine_ok q662 q663) (combine_ok q664 q665)))) (combine_ok (combine_ok (combine_ok (combine_ok q666 q667) (combine_ok q668 q669)) (combine_ok (combine_ok q670 q671) (combine_ok q672 q673))) (combine_ok (combine_ok (combine_ok q674 q675) (combine_ok q676 q677)) (combine_ok (combine_ok q678 q679) (combine_ok q680 (combine_ok q681 q682)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q683 q684) (combine_ok q685 q686)) (combine_ok (combine_ok q687 q688) (combine_ok q689 q690))) (combine_ok (combine_ok (combine_ok q691 q692) (combine_ok q693 q694)) (combine_ok (combine_ok q695 q696) (combine_ok q697 (combine_ok q698 q699))))) (combine_ok (combine_ok (combine_ok (combine_ok q700 q701) (combine_ok q702 q703)) (combine_ok (combine_ok q704 q705) (combine_ok q706 q707))) (combine_ok (combine_ok (combine_ok q708 q709) (combine_ok q710 q711)) (combine_ok (combine_ok q712 q713) (combine_ok q714 (combine_ok q715 q716))))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q717 q718) (combine_ok q719 q720)) (combine_ok (combine_ok q721 q722) (combine_ok q723 q724))) (combine_ok (combine_ok (combine_ok q725 q726) (combine_ok q727 q728)) (combine_ok (combine_ok q729 q730) (combine_ok q731 q732)))) (combine_ok (combine_ok (combine_ok (combine_ok q733 q734) (combine_ok q735 q736)) (combine_ok (combine_ok q737 q738) (combine_ok q739 q740))) (combine_ok (combine_ok (combine_ok q741 q742) (combine_ok q743 q744)) (combine_ok (combine_ok q745 q746) (combine_ok q747 (combine_ok q748 q749)))))) (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok q750 q751) (combine_ok q752 q753)) (combine_ok (combine_ok q754 q755) (combine_ok q756 q757))) (combine_ok (combine_ok (combine_ok q758 q759) (combine_ok q760 q761)) (combine_ok (combine_ok q762 q763) (combine_ok q764 (combine_ok q765 q766))))) (combine_ok (combine_ok (combine_ok (combine_ok q767 q768) (combine_ok q769 q770)) (combine_ok (combine_ok q771 q772) (combine_ok q773 q774))) (combine_ok (combine_ok (combine_ok q775 q776) (combine_ok q777 q778)) (combine_ok (combine_ok q779 q780) (combine_ok q781 (combine_ok q782 q783))))))))))
end TripleRoot

namespace TripleRoot

theorem window_done : Window := sweep_window finite_sweep

theorem conditional_only (h : Profile) : type_of% @OMA.S_oeis_a393710.main :=
  conditional_profile h prefix_done window_done
end TripleRoot


theorem OMA.solution : type_of% @OMA.S_oeis_a393710.main := by
  exact TripleRoot.conditional_only TripleRoot.prime_profile

