import OMAReductions.R_oeis_a191355_R1_H2_R2

-- Credit: @LRC07
/- Carry the root suffix and the two leading windows together. Up to
depth 12 the viable triples are checked by finite recursion. Past that
point there are only two shapes, both near the endpoint 0.73. The
cubic carry and the real-size constraints force every extension to
retain one of these shapes. Neither shape has equal root windows. -/
namespace OMA.Pal72
open OMA.S_oeis_a191355
variable {n N d s a b P : ℕ}

lemma digit (hi : d < (Nat.digits 10 n).length) :
    n / 10^d % 10 = (Nat.digits 10 n)[d] := by
  rw [Nat.self_div_pow_eq_ofDigits_drop d n (by decide : 2≤10),
    List.drop_eq_getElem_cons hi,Nat.ofDigits_cons,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide) (List.getElem_mem hi))]

lemma reflect (pal : IsPal n) (len : (Nat.digits 10 n).length=N) (hd : d<N) :
    n / 10^(N-(d+1)) = 10 * (n / 10^(N-d)) + n / 10^d % 10 := by
  have he : n / 10^d % 10 = n / 10^(N-(d+1)) % 10 := by
    rw [digit (by omega),digit (by omega)]
    have p := congrArg (fun l : List ℕ => l[d]?) pal
    change (Nat.digits 10 n).reverse[d]? = (Nat.digits 10 n)[d]? at p
    rw [List.getElem?_reverse (by omega),
      show (Nat.digits 10 n).length-1-d=N-(d+1) by omega,
      List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at p
    exact (Option.some.inj p).symm
  rw [he,show N-d=N-(d+1)+1 by omega,pow_succ,←Nat.div_div_eq_div_mul]
  omega

lemma cubeLength (pal : IsPal n) (len : (Nat.digits 10 n).length=N)
    (pos : 0<N) (h7 : n%10=7) : (Nat.digits 10 (n^3)).length=3*N := by
  have hi := (Nat.digits_length_le_iff (by decide : 1<10) n).mp len.le
  have h := reflect pal len pos
  simp [Nat.div_eq_of_lt hi,h7] at h
  have lo : 7*10^(N-1) ≤ n := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<10^(N-1))).mp
    exact h.ge
  have z := Nat.pow_le_pow_left lo 3
  rw [mul_pow,←pow_mul] at z
  have low : 10^(3*N-1) ≤ n^3 := by
    rw [show 3*N-1=(N-1)*3+2 by omega,pow_add]
    omega
  have high := Nat.pow_lt_pow_left hi (by decide : 3≠0)
  rw [←pow_mul,mul_comm N] at high
  have l := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr low
  have u := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr high
  omega


/-- At depth d, keep the last d digits of the root and the first d digits
of both the root and its cube. -/
abbrev Window := ℕ × ℕ × ℕ
def win (N n d : ℕ) : Window := (n%10^d,n/10^(N-d),n^3/10^(3*N-d))
def grow (P : ℕ) (w : Window) (i : ℕ) : Window :=
  let s := w.1 + P*i
  (s,10*w.2.1+i,10*w.2.2+s^3/P%10)

def fits (P : ℕ) (w : Window) : Prop :=
  w.2.1^3 < (w.2.2+1)*P^2 ∧ w.2.2*P^2 < (w.2.1+1)^3

instance (P : ℕ) (w : Window) : Decidable (fits P w) := by unfold fits; infer_instance

lemma extend (pal : IsPal n) (cp : IsPal (n^3))
    (len : (Nat.digits 10 n).length=N) (cl : (Nat.digits 10 (n^3)).length=3*N)
    (hd : d<N) : ∃ i : Fin 10, win N n (d+1) = grow (10^d) (win N n d) i := by
  let P := 10^d
  have e : (n%P + P*(n/P%10))^3/P%10 = n^3/P%10 := by
    have eq : n%P + P*(n/P%10) = n%(P*10) := Nat.mod_mul.symm
    rw [eq,←Nat.mod_mul_right_div_self _ P 10,←Nat.pow_mod,Nat.mod_mul_right_div_self]
  refine ⟨⟨n/P%10,Nat.mod_lt _ (by decide)⟩,?_⟩
  unfold win grow
  dsimp only
  rw [reflect pal len hd,reflect cp cl (by omega : d<3*N),pow_succ,Nat.mod_mul]
  exact congrArg (fun v => (n%P+P*(n/P%10),10*(n/10^(N-d))+n/P%10,10*(n^3/10^(3*N-d))+v)) e.symm

lemma valid (n : ℕ) (hd : d ≤ N) : fits (10^d) (win N n d) := by
  let t := 10^(N-d)
  let a := n/t
  let b := n^3/10^(3*N-d)
  have eq : 10^(3*N-d)=(10^d)^2*t^3 := by
    unfold t
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  have lo : a*t ≤ n := Nat.div_mul_le_self _ _
  have hi : n < (a+1)*t := (Nat.div_lt_iff_lt_mul (by unfold t;positivity)).mp (by exact Nat.lt_succ_self _)
  have u : b*10^(3*N-d) ≤ n^3 := Nat.div_mul_le_self _ _
  have v : n^3 < (b+1)*10^(3*N-d) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by exact Nat.lt_succ_self _)
  rw [eq,←mul_assoc] at u v
  have l := (Nat.pow_le_pow_left lo 3).trans_lt v
  have r := u.trans_lt (Nat.pow_lt_pow_left hi (by decide : 3≠0))
  rw [mul_pow a] at l
  rw [mul_pow (a+1)] at r
  exact ⟨Nat.lt_of_mul_lt_mul_right l,Nat.lt_of_mul_lt_mul_right r⟩


/-- Finite prefix sieve. Each row only has to contain all viable children
of the preceding row. -/
def pool : ℕ → List Window
  | 0 => [(0,0,0)]
  | 1 => [(7,7,3)]
  | 2 => [(7,70,34),(27,72,38)]
  | 3 => [(7,700,343),(207,702,347),(527,725,381),(727,727,385),(927,729,389)]
  | 4 => [(5527,7255,3818),(6727,7276,3852),(8727,7278,3856),(9927,7299,3890)]
  | 5 => [(66727,72766,38528),(78727,72787,38562),(98727,72789,38566),(99927,72999,38901)]
  | 6 => [(66727,727660,385289),(278727,727872,385624),(478727,727874,385628),(598727,727895,385662),(798727,727897,385666),(799927,729997,389012),(999927,729999,389016)]
  | 7 => [(6066727,7276606,3852890),(8066727,7276608,3852894),(4478727,7278744,3856286),(3598727,7278953,3856620),(7999927,7299997,3890165),(9999927,7299999,3890169)]
  | 8 => [(76066727,72766067,38528908),(88066727,72766088,38528942),(53598727,72789535,38566200),(79999927,72999997,38901695),(99999927,72999999,38901699)]
  | 9 => [(176066727,727660671,385289087),(588066727,727660885,385289426),(953598727,727895359,385662003),(799999927,729999997,389016995),(999999927,729999999,389016999)]
  | 10 => [(2176066727,7276606712,3852890870),(4176066727,7276606714,3852890874),(7999999927,7299999997,3890169995),(9999999927,7299999999,3890169999)]
  | 11 => [(42176066727,72766067124,38528908701),(79999999927,72999999997,38901699995),(99999999927,72999999999,38901699999)]
  | 12 => [(799999999927,729999999997,389016999995),(999999999927,729999999999,389016999999)]
  | _ => []

def allowed (d : ℕ) (s : ℕ) := (d=1 → s=7) ∧ (d=4 → s∈[5527,6727,8727,9927])
instance (d s : ℕ) : Decidable (allowed d s) := by unfold allowed;infer_instance

set_option maxHeartbeats 3000000 in
lemma checked : ∀ d : Fin 12, ∀ w ∈ pool d, ∀ i : Fin 10,
    let v := grow (10^d.val) w i
    allowed (d.val+1) v.1 → fits (10^(d.val+1)) v → v∈pool (d.val+1) := by
  decide +kernel

lemma early : ∀ d : Fin 12, 4 ≤ d.val → ∀ w ∈ pool d, w.1 ≠ w.2.1 := by
  decide +kernel

lemma seed (pal : IsPal n) (cp : IsPal (n^3))
    (len : (Nat.digits 10 n).length=N) (cl : (Nat.digits 10 (n^3)).length=3*N)
    (h7 : n%10=7) (h4 : n%10000∈[5527,6727,8727,9927])
    (hd : d≤N) (h12 : d≤12) : win N n d ∈ pool d := by
  induction d with
  | zero =>
    have u := (Nat.digits_length_le_iff (by decide : 1<10) n).mp len.le
    have v := (Nat.digits_length_le_iff (by decide : 1<10) (n^3)).mp cl.le
    simp [win,pool,Nat.mod_one,Nat.div_eq_of_lt u,Nat.div_eq_of_lt v]
  | succ d ih =>
    obtain ⟨i,e⟩ := extend pal cp len cl hd
    have a : allowed (d+1) (win N n (d+1)).1 := by
      constructor
      · intro h;rw [h];exact h7
      · intro h;rw [h];exact h4
    have b := valid n hd
    rw [e] at a b ⊢
    exact checked ⟨d,by omega⟩ _ (ih (by omega) (by omega)) i a b


/-- The first nonlinear term in (s+73) vanishes modulo 100 times L. -/
lemma carry {z l : ℕ} (hz : 1000000 ≤ z) (hl : 1≤l)
    (hs : s+73=100000*z*l) :
    s^3/(1000000*z)%10 = (15987*l-1)/10%10 := by
  have ge : 146 ≤ s := by nlinarith
  let L := 100000*z
  let k := 1000*z*l*l*(s-146)
  have eq : s^3+389017=L*(100*k+15987*l) := by
    calc
      s^3+389017 = (s+73)^2*(s-146)+15987*(s+73) := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ge
        rw [ht,Nat.add_sub_cancel_left];ring
      _ = _ := by rw [hs];unfold L k;ring
  have hL : 389017 < L := by unfold L;omega
  have h : s^3 / L = 100*k+15987*l-1 := by
    apply ((Nat.div_mod_unique (a:=s^3) (d:=100*k+15987*l-1) (c:=L-389017)
      (by omega : 0<L)).mpr _).1
    have m : L ≤ L*(100*k+15987*l) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [show 1000000*z=L*10 by unfold L;ring,←Nat.div_div_eq_div_mul,h]
  rw [show (100*k+15987*l-1)/10=(15987*l-1)/10+10*k by omega,Nat.add_mul_mod_self_left]


/-- Integer bounds for the slope of the cube on this very short interval. -/
lemma slope {z A B : ℕ} (hz : 1000000 ≤ z) (_hA : 1 ≤ A) (ha : A ≤ 30)
    (ea : a + A = 7300000*z) (eb : b + B = 3890170*z)
    (lo : a^3 < (b+1)*(10000000*z)^2) (hi : b*(10000000*z)^2 < (a+1)^3) :
    10000*B < 15987*A+10000 ∧ 15987*(A-1) ≤ 10000*B := by
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_le_iff_le_add]
  zify at *
  rw [show (a:ℤ)=7300000*z-A by linarith,show (b:ℤ)=3890170*z-B by linarith] at lo hi
  constructor
  · by_contra! bad
    have e := mul_le_mul_of_nonneg_right bad (sq_nonneg (z:ℤ))
    have g := mul_nonneg (sq_nonneg (A:ℤ)) (by linarith : 0≤3*7300000*(z:ℤ)-A)
    linarith only [lo,e,g]
  · by_contra! bad
    have e := mul_le_mul_of_nonneg_right (show 10000*(B:ℤ)+15987+1 ≤ 15987*A by omega)
      (sq_nonneg (z:ℤ))
    have l : ((A:ℤ)-1)^2 ≤ 900 := by nlinarith
    have err := mul_le_mul_of_nonneg_right l (by linarith : 0≤(z:ℤ))
    have k := mul_le_mul_of_nonneg_right hz (by linarith : 0≤(z:ℤ))
    have p : 0≤((A:ℤ)-1)^3 := pow_nonneg (by linarith) _
    linarith only [hi,e,err,k,p,hz]


def rows : List Window := [(10,1,1),(8,3,5)]

def stable (z : ℕ) (w : Window) : Prop :=
  ∃ r ∈ rows, w.1+73=100000*z*r.1 ∧ w.2.1+r.2.1=730000*z ∧ w.2.2+r.2.2=389017*z

instance (z : ℕ) (w : Window) : Decidable (stable z w) := by unfold stable;infer_instance

lemma transitions : ∀ r ∈ rows, ∀ i : Fin 10,
    let l := r.1+10*i.val
    let A := 10*r.2.1-i.val
    let B := 10*r.2.2-((15987*l-1)/10%10)
    10000*B < 15987*A+10000 ∧ 15987*(A-1) ≤ 10000*B →
      (l/10,A,B) ∈ rows ∧ l=10*(l/10) := by
  decide +kernel

lemma closed {z : ℕ} {w : Window} (hz : 1000000 ≤ z) (h : stable z w)
    (i : Fin 10) (hfit : fits (10000000*z) (grow (1000000*z) w i)) :
    stable (10*z) (grow (1000000*z) w i) := by
  obtain ⟨r,hr,hs,ha,hb⟩ := h
  let l := r.1+10*i.val
  let A := 10*r.2.1-i.val
  let B := 10*r.2.2-((15987*l-1)/10%10)
  let v := grow (1000000*z) w i
  have bounds : 1 ≤ r.1 ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 3 ∧ 1 ≤ r.2.2 := by
    simp [rows] at hr
    rcases hr with rfl|rfl <;> decide
  have e : v.1+73=100000*z*l := by
    change w.1+1000000*z*i.val+73=_
    unfold l
    rw [add_right_comm,hs]
    ring
  have cub := carry hz (by unfold l;omega : 1≤l) e
  have ea : v.2.1 + A = 7300000*z := by
    change 10*w.2.1+i.val+A=_
    unfold A
    omega
  have eb : v.2.2 + B = 3890170*z := by
    change 10*w.2.2+v.1^3/(1000000*z)%10+B=_
    rw [cub]
    unfold B
    omega
  have t := slope hz (by unfold A;omega) (by unfold A;omega) ea eb hfit.1 hfit.2
  obtain ⟨mem,eq⟩ := transitions r hr i t
  refine ⟨(l/10,A,B),mem,?_,?_,?_⟩
  · change v.1+73=100000*(10*z)*(l/10)
    change l=10*(l/10) at eq
    rw [e]
    calc
      _ = 100000*z*(10*(l/10)) := congrArg (fun a => 100000*z*a) eq
      _ = _ := by ring
  · change v.2.1+A=_
    omega
  · change v.2.2+B=_
    omega


lemma exclude (hn : 1000 ≤ n) (h4 : n%10000∈[5527,6727,8727,9927])
    (pal : IsPal n) (cp : IsPal (n^3)) : False := by
  let N := (Nat.digits 10 n).length
  have hn4 : 4≤N := (Nat.lt_digits_length_iff (by decide : 1<10) n (k:=3)).mpr hn
  have h7 : n%10=7 := by simp at h4;omega
  have len : (Nat.digits 10 n).length=N := rfl
  have cl := cubeLength pal len (by omega) h7
  have eq : (win N n N).1=(win N n N).2.1 := by
    have lt := (Nat.digits_length_le_iff (by decide : 1<10) _).mp len.le
    simp [win,Nat.mod_eq_of_lt lt]
  by_cases sn : N<12
  · exact early ⟨N,sn⟩ hn4 _ (seed pal cp len cl h7 h4 le_rfl sn.le) eq
  have extendsAll (m : ℕ) (hd : 12+m ≤ N) :
      stable (1000000*10^m) (win N n (12+m)) := by
    induction m with
    | zero =>
      have start : ∀ w ∈ pool 12,stable 1000000 w := by decide +kernel
      rw [pow_zero,mul_one]
      exact start _ (seed pal cp len cl h7 h4 hd le_rfl)
    | succ m ih =>
      obtain ⟨i,he⟩ := extend pal cp len cl (show 12+m<N by omega)
      have hv := valid n hd
      rw [show 12+m.succ=12+m+1 by omega,he] at hv ⊢
      have p : 10^(12+m)=1000000*(1000000*10^m) := by rw [pow_add];ring
      rw [pow_succ,p,show 1000000*(1000000*10^m)*10=10000000*(1000000*10^m) by ring] at hv
      rw [p,pow_succ,show 1000000*(10^m*10)=10*(1000000*10^m) by ring]
      exact closed (Nat.le_mul_of_pos_right _ (by positivity)) (ih (by omega)) i hv
  have t := extendsAll (N-12) (by omega)
  rw [show 12+(N-12)=N by omega] at t
  obtain ⟨r,hr,hs,ha,_⟩ := t
  have z : 0<10^(N-12) := by positivity
  simp [rows] at hr
  rcases hr with rfl|rfl <;> dsimp only at hs ha <;> omega

end OMA.Pal72

theorem OMA.solution : OMA.R_oeis_a191355_R1_H2_R2.H2 := by
  intro n hn hs hp hc
  exact OMA.Pal72.exclude hn hs hp hc
