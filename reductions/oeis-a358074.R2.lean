import OMAStatements.S_oeis_a358074

-- With the two remaining cases excluded, every positive integer has at most three
-- representations as a square plus a factorial. The finite certificate covers j ≤ 18.
-- H1 excludes a residual quadruple whose last square is zero, using the index
-- gaps and the prime restriction on l. H2 excludes a residual quadruple with a
-- positive last square, using both gap cost bounds and higher divisibility.
-- Credit: @sn31122

open OMA.S_oeis_a358074

private theorem three_gap_dvd (m a b c : ℤ)
    (hb : m ∣ b^2 - a^2) (hc : m ∣ c^2 - a^2) :
    m ∣ (a-b)*(a-c)*(b-c) := by
  obtain ⟨u, hu⟩ := hb
  obtain ⟨v, hv⟩ := hc
  refine ⟨u*(c-a)-v*(b-a), ?_⟩
  calc
    (a-b)*(a-c)*(b-c) = (b^2-a^2)*(c-a)-(c^2-a^2)*(b-a) := by ring
    _ = m*(u*(c-a)-v*(b-a)) := by rw [hu, hv]; ring

private theorem four_gap_dvd (m n a b c d : ℤ)
    (hmn : m ∣ n) (ha : m ∣ a^2-d^2)
    (hb : n ∣ b^2-d^2) (hc : n ∣ c^2-d^2) :
    m*n ∣ (a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d) := by
  obtain ⟨h, hh⟩ := hmn
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  refine ⟨(c-d)*v*u*(a-b)-(b-d)*w*u*(a-c)+(a-d)*h*w*v*(b-c), ?_⟩
  calc
    (a-b)*(a-c)*(a-d)*(b-c)*(b-d)*(c-d) =
        (c-d)*(b^2-d^2)*(a^2-d^2)*(a-b) -
        (b-d)*(c^2-d^2)*(a^2-d^2)*(a-c) +
        (a-d)*(c^2-d^2)*(b^2-d^2)*(b-c) := by ring
    _ = m*n*((c-d)*v*u*(a-b)-(b-d)*w*u*(a-c)+(a-d)*h*w*v*(b-c)) := by
      rw [hu, hv, hw, hh]
      ring

private theorem square_factorial_four_dvd (i j k l x y z w N : ℕ)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N) :
    ((i.factorial : ℤ)*(j.factorial : ℤ)) ∣
      ((x:ℤ)-y)*((x:ℤ)-z)*((x:ℤ)-w)*((y:ℤ)-z)*((y:ℤ)-w)*((z:ℤ)-w) := by
  have dij : (i.factorial : ℤ) ∣ (j.factorial : ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial hij.le
  have djl : (j.factorial : ℤ) ∣ (l.factorial : ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial (hjk.trans hkl).le
  have djk : (j.factorial : ℤ) ∣ (k.factorial : ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial hjk.le
  have dil := dij.trans djl
  zify at hx hy hz hw
  apply four_gap_dvd _ _ _ _ _ _ dij
  · rw [show (x : ℤ)^2-(w : ℤ)^2=(l.factorial : ℤ)-(i.factorial : ℤ) by linarith]
    exact dvd_sub dil (dvd_refl _)
  · rw [show (y : ℤ)^2-(w : ℤ)^2=(l.factorial : ℤ)-(j.factorial : ℤ) by linarith]
    exact dvd_sub djl (dvd_refl _)
  · rw [show (z : ℤ)^2-(w : ℤ)^2=(l.factorial : ℤ)-(k.factorial : ℤ) by linarith]
    exact dvd_sub djl djk

private theorem ordered_roots {i j x y N : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N) : y < x := by
  have hf := Nat.factorial_lt_of_lt hi hij
  by_contra! h
  have hp := Nat.pow_le_pow_left h 2
  omega

private theorem gap_mul_le {u v fu fv t : ℤ} (huv : v ≤ u) (ht : t ≤ u+v)
    (hf : 0 ≤ fu) (he : u^2+fu=v^2+fv) : (u-v)*t ≤ fv := by
  calc
    (u-v)*t ≤ (u-v)*(u+v) := mul_le_mul_of_nonneg_left ht (by omega)
    _ = fv-fu := by nlinarith
    _ ≤ fv := by omega

private theorem four_gap_size (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N) :
    i.factorial * (z+w)^6 ≤ k.factorial^2 * l.factorial^3 := by
  have hdiv := square_factorial_four_dvd i j k l x y z w N hij hjk hkl hx hy hz hw
  have hxy := ordered_roots hi hij hx hy
  have hyz := ordered_roots (by omega) hjk hy hz
  have hzw := ordered_roots (by omega) hkl hz hw
  zify at hx hy hz hw hxy hyz hzw
  let X : ℤ := x
  let Y : ℤ := y
  let Z : ℤ := z
  let W : ℤ := w
  let A : ℤ := i.factorial
  let B : ℤ := j.factorial
  let C : ℤ := k.factorial
  let D : ℤ := l.factorial
  let T := Z+W
  have hXY : Y < X := hxy
  have hYZ : Z < Y := hyz
  have hZW : W < Z := hzw
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; exact_mod_cast Nat.factorial_pos j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : 0 ≤ T := by dsimp [T,Z,W]; positivity
  have ex : X^2+A=(N:ℤ) := hx
  have ey : Y^2+B=(N:ℤ) := hy
  have ez : Z^2+C=(N:ℤ) := hz
  have ew : W^2+D=(N:ℤ) := hw
  have h1 : (X-Y)*T ≤ B := gap_mul_le (by omega) (by dsimp [T]; omega) hA (ex.trans ey.symm)
  have h2 : (X-Z)*T ≤ C := gap_mul_le (by omega) (by dsimp [T]; omega) hA (ex.trans ez.symm)
  have h3 : (X-W)*T ≤ D := gap_mul_le (by omega) (by dsimp [T]; omega) hA (ex.trans ew.symm)
  have h4 : (Y-Z)*T ≤ C := gap_mul_le (by omega) (by dsimp [T]; omega) hB.le (ey.trans ez.symm)
  have h5 : (Y-W)*T ≤ D := gap_mul_le (by omega) (by dsimp [T]; omega) hB.le (ey.trans ew.symm)
  have h6 : (Z-W)*T ≤ D := gap_mul_le (by omega) (by dsimp [T]; omega) hC (ez.trans ew.symm)
  have hp1 : 0 < X-Y := by omega
  have hp2 : 0 < X-Z := by omega
  have hp3 : 0 < X-W := by omega
  have hp4 : 0 < Y-Z := by omega
  have hp5 : 0 < Y-W := by omega
  have hp6 : 0 < Z-W := by omega
  have hprod : 0 < (X-Y)*(X-Z)*(X-W)*(Y-Z)*(Y-W)*(Z-W) := by positivity
  have hdiv' : A*B ∣ (X-Y)*(X-Z)*(X-W)*(Y-Z)*(Y-W)*(Z-W) := hdiv
  have hbase := Int.le_of_dvd hprod hdiv'
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp : A*B*T^6 ≤ B*(C^2*D^3) := by
    calc
      A*B*T^6 ≤ ((X-Y)*(X-Z)*(X-W)*(Y-Z)*(Y-W)*(Z-W))*T^6 :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = ((X-Y)*T)*((X-Z)*T)*((X-W)*T)*((Y-Z)*T)*((Y-W)*T)*((Z-W)*T) := by ring
      _ ≤ B*C*D*C*D*D := by gcongr
      _ = B*(C^2*D^3) := by ring
  have hp' : B*(A*T^6) ≤ B*(C^2*D^3) := by linarith only [hp]
  have final := le_of_mul_le_mul_left hp' hB
  dsimp [A,T,Z,W,C,D] at final
  exact_mod_cast final


-- The second index gives an a priori finite search range for all later indices.
private theorem factorial_index_bound (i j l x y w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hw : w^2+l.factorial=N) : l < 2*j := by
  have hfac := Nat.factorial_lt_of_lt hi hij
  have hxy : y < x := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  have hy' : y+1 ≤ x := hxy
  have hsq := Nat.pow_le_pow_left hy' 2
  have hgap : 2*y+1+i.factorial ≤ j.factorial := by nlinarith only [hsq,hx,hy]
  have hpos := Nat.factorial_pos i
  have hB : 2 ≤ j.factorial := by
    calc
      2 = (2:ℕ).factorial := by decide
      _ ≤ j.factorial := Nat.factorial_le (by omega)
  have hY : y+1 ≤ j.factorial := by omega
  have hY2 := Nat.pow_le_pow_left hY 2
  have hN : N < j.factorial^2 := by nlinarith only [hy,hY2,hgap,hpos,hB]
  have hpow : j.factorial ≤ (j+1)^j :=
    le_trans (Nat.factorial_le_pow j) (Nat.pow_le_pow_left (Nat.le_succ j) j)
  have hlarge : j.factorial^2 ≤ (j+j).factorial := by
    calc
      j.factorial^2 = j.factorial*j.factorial := by ring
      _ ≤ j.factorial*(j+1)^j := Nat.mul_le_mul_left _ hpow
      _ ≤ (j+j).factorial := Nat.factorial_mul_pow_le_factorial
  by_contra! h
  have hf : (j+j).factorial ≤ l.factorial := Nat.factorial_le (by omega)
  omega

-- Sharp uniform upper bound (attained for A=1 and an adjacent pair).
private theorem factorial_pair_size (i j x y N : ℕ)
    (hi : 1 ≤ i) (hij : i < j)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N) :
    4*N ≤ j.factorial^2+4 := by
  have hfac := Nat.factorial_lt_of_lt hi hij
  have hxy : y < x := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  have hy' : y+1 ≤ x := hxy
  have hsq := Nat.pow_le_pow_left hy' 2
  have hgap : 2*y+1+i.factorial ≤ j.factorial := by nlinarith only [hsq,hx,hy]
  have hpos := Nat.factorial_pos i
  have hh : 2*y+2 ≤ j.factorial := by omega
  zify at hh hy ⊢
  have hnon : 0 ≤ (j.factorial : ℤ)-2-2*y := by omega
  have hnon' : 0 ≤ (j.factorial : ℤ)-2+2*y := by omega
  have hp := mul_nonneg hnon hnon'
  nlinarith only [hp,hy]


private def modPowFuel (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f+1, n =>
    let t := modPowFuel m a f (n/2)
    if n%2=0 then (t*t)%m else (t*t*a)%m

private theorem modPowFuel_cast (m a f n : ℕ) (hn : n < 2^f) :
    (modPowFuel m a f n : ZMod m) = (a:ZMod m)^n := by
  induction f generalizing n with
  | zero =>
    have he : n=0 := by simpa using hn
    subst n
    simp [modPowFuel,ZMod.natCast_mod]
  | succ f ih =>
    have hn' : n/2 < 2^f := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      simpa [pow_succ] using hn
    have hi := ih (n/2) hn'
    have he := Nat.mod_add_div n 2
    simp only [modPowFuel]
    split
    · rename_i h
      have hn0 : n=n/2+n/2 := by omega
      rw [ZMod.natCast_mod,Nat.cast_mul,hi,←pow_add,←hn0]
    · rename_i h
      have hn1 : n=n/2+n/2+1 := by omega
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,hi,←pow_add,←pow_succ,←hn1]

private theorem pratt_from_factors (p a f : ℕ) (fs : List ℕ)
    (hp : 1<p) (hsize : p<2^f)
    (hprod : fs.prod=p-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hpow : modPowFuel p a f (p-1)=1)
    (hcheck : fs.all (fun q => decide (modPowFuel p a f ((p-1)/q) ≠ 1)) = true)
    (hsmall : ∀ n : ℕ, n < p → modPowFuel p a f n < p) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [←modPowFuel_cast p a f (p-1) (by omega),hpow,Nat.cast_one]
  · intro q hq hqd he
    have hmem : q ∈ fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod.symm ▸ hqd)
    have hc := of_decide_eq_true (List.all_eq_true.mp hcheck q hmem)
    have hd : (p-1)/q < p := by
      have h := Nat.div_le_self (p-1) q
      omega
    rw [←modPowFuel_cast p a f ((p-1)/q) (by omega)] at he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (hsmall _ hd),Nat.mod_eq_of_lt hp] at hv
    exact hc hv

private theorem modPowFuel_small (m a f n : ℕ) (hm : 0 < m) : modPowFuel m a f n < m := by
  cases f with
  | zero => exact Nat.mod_lt _ hm
  | succ f => simp only [modPowFuel]; split <;> exact Nat.mod_lt _ hm

private theorem pratt_check (p a f : ℕ) (fs : List ℕ)
    (hp : 1<p) (hsize : p<2^f)
    (hprod : fs.prod=p-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hpow : modPowFuel p a f (p-1)=1)
    (hcheck : fs.all (fun q => decide (modPowFuel p a f ((p-1)/q) ≠ 1)) = true) : p.Prime :=
  pratt_from_factors p a f fs hp hsize hprod hprime hpow hcheck (fun n _ => modPowFuel_small p a f n (by omega))



private def candidate (i j d : ℕ) : ℕ :=
  (((j.factorial-i.factorial)/d-d)/2)^2+j.factorial

private def later (j N : ℕ) : List ℕ :=
  (List.range (2*j)).filter fun k => decide (j < k ∧ k.factorial ≤ N ∧ (N-k.factorial).sqrt^2 = N-k.factorial)

private def checkGap (i j d : ℕ) : Bool :=
  if 1 ≤ i ∧ i < j ∧ 0 < d ∧ (j.factorial-i.factorial)%d = 0 ∧ d ≤ (j.factorial-i.factorial)/d ∧ ((j.factorial-i.factorial)/d-d)%2 = 0 then
    decide ((later j (candidate i j d)).length ≤ 1)
  else true

private def gapLimit (j : ℕ) : ℕ := j.factorial / (2*((j+2).factorial-j.factorial).sqrt+1)

private theorem gapLimit_bound (i j l x y w N : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hjl : j+2 ≤ l) (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hw : w^2+l.factorial=N) : x-y ≤ gapLimit j := by
  have hf := Nat.factorial_lt_of_lt hi hij
  have hxy : y < x := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  have hle := Nat.factorial_le hjl
  have hs : (j+2).factorial-j.factorial ≤ y^2 := by omega
  have hs' : ((j+2).factorial-j.factorial).sqrt ≤ y := by
    calc
      _ ≤ (y*y).sqrt := Nat.sqrt_le_sqrt (by simpa [pow_two] using hs)
      _ = y := Nat.sqrt_eq y
  have hgap : x-y+2*y = x+y := by omega
  have hprod : (x-y)*(x+y)+i.factorial = j.factorial := by
    zify [hxy.le] at hx hy ⊢
    nlinarith only [hx,hy]
  unfold gapLimit
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    (x-y)*(2*((j+2).factorial-j.factorial).sqrt+1) ≤ (x-y)*(x+y) := by
      apply Nat.mul_le_mul_left
      omega
    _ ≤ j.factorial := by omega

private def factorProd (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun pe => pe.1^pe.2).prod

private def checkDivisors (i j lim : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], d => if d ≤ lim then checkGap i j d else true
  | (p,e)::fs, d => (List.range (e+1)).all fun k =>
      if d*p^k ≤ lim then checkDivisors i j lim fs (d*p^k) else true

private theorem checkDivisors_complete (i j lim : ℕ) (fs : List (ℕ × ℕ)) (d v : ℕ)
    (hpr : ∀ pe ∈ fs, pe.1.Prime) (hv : 0 < v) (hdvd : v ∣ factorProd fs)
    (hlim : d*v ≤ lim) (hc : checkDivisors i j lim fs d = true) :
    checkGap i j (d*v) = true := by
  induction fs generalizing d v with
  | nil =>
    have he : v=1 := Nat.dvd_one.mp (by simpa [factorProd] using hdvd)
    subst v
    simpa [checkDivisors,show d≤lim by simpa using hlim] using hc
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    have hp := hpr (p,e) List.mem_cons_self
    have hpr' : ∀ pe ∈ fs, pe.1.Prime := fun pe h => hpr pe (List.mem_cons_of_mem _ h)
    have hdvd' : v ∣ p^e * factorProd fs := by simpa [factorProd] using hdvd
    obtain ⟨u,t,hu,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd'
    obtain ⟨k,hk,rfl⟩ := Nat.dvd_prime_pow hp |>.mp hu
    have htpos : 0 < t := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hv
    have hlim' : (d*p^k)*t ≤ lim := by simpa [mul_assoc] using hlim
    have hpre : d*p^k ≤ lim := by
      calc
        d*p^k = (d*p^k)*1 := by simp
        _ ≤ (d*p^k)*t := Nat.mul_le_mul_left _ (by omega)
        _ ≤ lim := hlim'
    simp only [checkDivisors] at hc
    have hc' := List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))
    simp only [if_pos hpre] at hc'
    simpa [mul_assoc] using ih (d*p^k) t hpr' htpos ht hlim' hc'

private theorem certified_pair (i j d : ℕ) (fs : List (ℕ × ℕ))
    (hpr : ∀ pe ∈ fs, pe.1.Prime) (hprod : factorProd fs = j.factorial-i.factorial)
    (hc : checkDivisors i j (gapLimit j) fs 1 = true)
    (hd : 0 < d) (hdvd : d ∣ j.factorial-i.factorial) (hlim : d ≤ gapLimit j) :
    checkGap i j d = true := by
  have h := checkDivisors_complete i j (gapLimit j) fs 1 d hpr hd (hprod.symm ▸ hdvd)
    (by simpa using hlim) hc
  simpa using h


private theorem certPrime_2 : Nat.Prime 2 := by norm_num

private theorem certPrime_3 : Nat.Prime 3 := by norm_num

private theorem certPrime_5 : Nat.Prime 5 := by norm_num

private theorem certPrime_7 : Nat.Prime 7 := by norm_num

private theorem certPrime_11 : Nat.Prime 11 := by norm_num

private theorem certPrime_13 : Nat.Prime 13 := by norm_num

private theorem certPrime_17 : Nat.Prime 17 := by norm_num

private theorem certPrime_19 : Nat.Prime 19 := by norm_num

private theorem certPrime_23 : Nat.Prime 23 := by norm_num

private theorem certPrime_29 : Nat.Prime 29 := by norm_num

private theorem certPrime_31 : Nat.Prime 31 := by norm_num

private theorem certPrime_37 : Nat.Prime 37 := by norm_num

private theorem certPrime_41 : Nat.Prime 41 := by norm_num

private theorem certPrime_43 : Nat.Prime 43 := by norm_num

private theorem certPrime_47 : Nat.Prime 47 := by norm_num

private theorem certPrime_53 : Nat.Prime 53 := by norm_num

private theorem certPrime_59 : Nat.Prime 59 := by norm_num

private theorem certPrime_61 : Nat.Prime 61 := by norm_num

private theorem certPrime_67 : Nat.Prime 67 := by norm_num

private theorem certPrime_71 : Nat.Prime 71 := by norm_num

private theorem certPrime_73 : Nat.Prime 73 := by norm_num

private theorem certPrime_79 : Nat.Prime 79 := by norm_num

private theorem certPrime_83 : Nat.Prime 83 := by norm_num

private theorem certPrime_89 : Nat.Prime 89 := by norm_num

private theorem certPrime_97 : Nat.Prime 97 := by norm_num

private theorem certPrime_101 : Nat.Prime 101 := by norm_num

private theorem certPrime_103 : Nat.Prime 103 := by norm_num

private theorem certPrime_107 : Nat.Prime 107 := by norm_num

private theorem certPrime_109 : Nat.Prime 109 := by norm_num

private theorem certPrime_113 : Nat.Prime 113 := by norm_num

private theorem certPrime_131 : Nat.Prime 131 := by norm_num

private theorem certPrime_137 : Nat.Prime 137 := by norm_num

private theorem certPrime_139 : Nat.Prime 139 := by norm_num

private theorem certPrime_149 : Nat.Prime 149 := by norm_num

private theorem certPrime_151 : Nat.Prime 151 := by norm_num

private theorem certPrime_163 : Nat.Prime 163 := by norm_num

private theorem certPrime_167 : Nat.Prime 167 := by norm_num

private theorem certPrime_173 : Nat.Prime 173 := by norm_num

private theorem certPrime_181 : Nat.Prime 181 := by norm_num

private theorem certPrime_193 : Nat.Prime 193 := by norm_num

private theorem certPrime_197 : Nat.Prime 197 := by norm_num

private theorem certPrime_199 : Nat.Prime 199 := by norm_num

private theorem certPrime_223 : Nat.Prime 223 := by norm_num

private theorem certPrime_227 : Nat.Prime 227 := by norm_num

private theorem certPrime_229 : Nat.Prime 229 := by norm_num

private theorem certPrime_239 : Nat.Prime 239 := by norm_num

private theorem certPrime_257 : Nat.Prime 257 := by norm_num

private theorem certPrime_263 : Nat.Prime 263 := by norm_num

private theorem certPrime_269 : Nat.Prime 269 := by norm_num

private theorem certPrime_271 : Nat.Prime 271 := by norm_num

private theorem certPrime_277 : Nat.Prime 277 := by norm_num

private theorem certPrime_281 : Nat.Prime 281 := by norm_num

private theorem certPrime_293 : Nat.Prime 293 := by norm_num

private theorem certPrime_307 : Nat.Prime 307 := by norm_num

private theorem certPrime_317 : Nat.Prime 317 := by norm_num

private theorem certPrime_337 : Nat.Prime 337 := by norm_num

private theorem certPrime_347 : Nat.Prime 347 := by norm_num

private theorem certPrime_353 : Nat.Prime 353 := by norm_num

private theorem certPrime_359 : Nat.Prime 359 := by norm_num

private theorem certPrime_373 : Nat.Prime 373 := by norm_num

private theorem certPrime_379 : Nat.Prime 379 := by norm_num

private theorem certPrime_397 : Nat.Prime 397 := by norm_num

private theorem certPrime_409 : Nat.Prime 409 := by norm_num

private theorem certPrime_431 : Nat.Prime 431 := by norm_num

private theorem certPrime_433 : Nat.Prime 433 := by norm_num

private theorem certPrime_449 : Nat.Prime 449 := by norm_num

private theorem certPrime_467 : Nat.Prime 467 := by norm_num

private theorem certPrime_487 : Nat.Prime 487 := by norm_num

private theorem certPrime_491 : Nat.Prime 491 := by norm_num

private theorem certPrime_503 : Nat.Prime 503 := by norm_num

private theorem certPrime_509 : Nat.Prime 509 := by norm_num

private theorem certPrime_523 : Nat.Prime 523 := by norm_num

private theorem certPrime_547 : Nat.Prime 547 := by norm_num

private theorem certPrime_563 : Nat.Prime 563 := by norm_num

private theorem certPrime_599 : Nat.Prime 599 := by norm_num

private theorem certPrime_619 : Nat.Prime 619 := by norm_num

private theorem certPrime_631 : Nat.Prime 631 := by norm_num

private theorem certPrime_641 : Nat.Prime 641 := by norm_num

private theorem certPrime_659 : Nat.Prime 659 := by norm_num

private theorem certPrime_661 : Nat.Prime 661 := by norm_num

private theorem certPrime_709 : Nat.Prime 709 := by norm_num

private theorem certPrime_719 : Nat.Prime 719 := by norm_num

private theorem certPrime_727 : Nat.Prime 727 := by norm_num

private theorem certPrime_743 : Nat.Prime 743 := by norm_num

private theorem certPrime_787 : Nat.Prime 787 := by norm_num

private theorem certPrime_839 : Nat.Prime 839 := by norm_num

private theorem certPrime_883 : Nat.Prime 883 := by norm_num

private theorem certPrime_911 : Nat.Prime 911 := by norm_num

private theorem certPrime_929 : Nat.Prime 929 := by norm_num

private theorem certPrime_953 : Nat.Prime 953 := by norm_num

private theorem certPrime_977 : Nat.Prime 977 := by norm_num

private theorem certPrime_1013 : Nat.Prime 1013 := by
  apply pratt_check 1013 3 11 [2, 2, 11, 23] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_23]

private theorem certPrime_1019 : Nat.Prime 1019 := by
  apply pratt_check 1019 2 11 [2, 509] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_509]

private theorem certPrime_1021 : Nat.Prime 1021 := by
  apply pratt_check 1021 10 11 [2, 2, 3, 5, 17] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_17]

private theorem certPrime_1039 : Nat.Prime 1039 := by
  apply pratt_check 1039 3 12 [2, 3, 173] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_173]

private theorem certPrime_1061 : Nat.Prime 1061 := by
  apply pratt_check 1061 2 12 [2, 2, 5, 53] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_53]

private theorem certPrime_1069 : Nat.Prime 1069 := by
  apply pratt_check 1069 6 12 [2, 2, 3, 89] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_89]

private theorem certPrime_1093 : Nat.Prime 1093 := by
  apply pratt_check 1093 5 12 [2, 2, 3, 7, 13] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_7, certPrime_13]

private theorem certPrime_1123 : Nat.Prime 1123 := by
  apply pratt_check 1123 2 12 [2, 3, 11, 17] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_11, certPrime_17]

private theorem certPrime_1151 : Nat.Prime 1151 := by
  apply pratt_check 1151 17 12 [2, 5, 5, 23] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_23]

private theorem certPrime_1163 : Nat.Prime 1163 := by
  apply pratt_check 1163 5 12 [2, 7, 83] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_83]

private theorem certPrime_1201 : Nat.Prime 1201 := by
  apply pratt_check 1201 11 12 [2, 2, 2, 2, 3, 5, 5] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5]

private theorem certPrime_1249 : Nat.Prime 1249 := by
  apply pratt_check 1249 7 12 [2, 2, 2, 2, 2, 3, 13] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_13]

private theorem certPrime_1319 : Nat.Prime 1319 := by
  apply pratt_check 1319 13 12 [2, 659] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_659]

private theorem certPrime_1373 : Nat.Prime 1373 := by
  apply pratt_check 1373 2 12 [2, 2, 7, 7, 7] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7]

private theorem certPrime_1409 : Nat.Prime 1409 := by
  apply pratt_check 1409 3 12 [2, 2, 2, 2, 2, 2, 2, 11] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11]

private theorem certPrime_1439 : Nat.Prime 1439 := by
  apply pratt_check 1439 7 12 [2, 719] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_719]

private theorem certPrime_1483 : Nat.Prime 1483 := by
  apply pratt_check 1483 2 12 [2, 3, 13, 19] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_13, certPrime_19]

private theorem certPrime_1487 : Nat.Prime 1487 := by
  apply pratt_check 1487 5 12 [2, 743] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_743]

private theorem certPrime_1499 : Nat.Prime 1499 := by
  apply pratt_check 1499 2 12 [2, 7, 107] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_107]

private theorem certPrime_1511 : Nat.Prime 1511 := by
  apply pratt_check 1511 11 12 [2, 5, 151] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_151]

private theorem certPrime_1601 : Nat.Prime 1601 := by
  apply pratt_check 1601 3 12 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5]

private theorem certPrime_1697 : Nat.Prime 1697 := by
  apply pratt_check 1697 3 12 [2, 2, 2, 2, 2, 53] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_53]

private theorem certPrime_1709 : Nat.Prime 1709 := by
  apply pratt_check 1709 3 12 [2, 2, 7, 61] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_61]

private theorem certPrime_1733 : Nat.Prime 1733 := by
  apply pratt_check 1733 2 12 [2, 2, 433] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_433]

private theorem certPrime_1747 : Nat.Prime 1747 := by
  apply pratt_check 1747 2 12 [2, 3, 3, 97] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_97]

private theorem certPrime_1753 : Nat.Prime 1753 := by
  apply pratt_check 1753 7 12 [2, 2, 2, 3, 73] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_73]

private theorem certPrime_1777 : Nat.Prime 1777 := by
  apply pratt_check 1777 5 12 [2, 2, 2, 2, 3, 37] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_37]

private theorem certPrime_1823 : Nat.Prime 1823 := by
  apply pratt_check 1823 5 12 [2, 911] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_911]

private theorem certPrime_1907 : Nat.Prime 1907 := by
  apply pratt_check 1907 2 12 [2, 953] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_953]

private theorem certPrime_1993 : Nat.Prime 1993 := by
  apply pratt_check 1993 5 12 [2, 2, 2, 3, 83] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_83]

private theorem certPrime_1999 : Nat.Prime 1999 := by
  apply pratt_check 1999 3 12 [2, 3, 3, 3, 37] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_37]

private theorem certPrime_2027 : Nat.Prime 2027 := by
  apply pratt_check 2027 2 12 [2, 1013] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1013]

private theorem certPrime_2039 : Nat.Prime 2039 := by
  apply pratt_check 2039 7 12 [2, 1019] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1019]

private theorem certPrime_2081 : Nat.Prime 2081 := by
  apply pratt_check 2081 3 13 [2, 2, 2, 2, 2, 5, 13] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_13]

private theorem certPrime_2083 : Nat.Prime 2083 := by
  apply pratt_check 2083 2 13 [2, 3, 347] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_347]

private theorem certPrime_2087 : Nat.Prime 2087 := by
  apply pratt_check 2087 5 13 [2, 7, 149] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_149]

private theorem certPrime_2113 : Nat.Prime 2113 := by
  apply pratt_check 2113 5 13 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_11]

private theorem certPrime_2137 : Nat.Prime 2137 := by
  apply pratt_check 2137 10 13 [2, 2, 2, 3, 89] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_89]

private theorem certPrime_2333 : Nat.Prime 2333 := by
  apply pratt_check 2333 2 13 [2, 2, 11, 53] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_53]

private theorem certPrime_2351 : Nat.Prime 2351 := by
  apply pratt_check 2351 13 13 [2, 5, 5, 47] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_47]

private theorem certPrime_2393 : Nat.Prime 2393 := by
  apply pratt_check 2393 3 13 [2, 2, 2, 13, 23] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_13, certPrime_23]

private theorem certPrime_2609 : Nat.Prime 2609 := by
  apply pratt_check 2609 3 13 [2, 2, 2, 2, 163] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_163]

private theorem certPrime_2689 : Nat.Prime 2689 := by
  apply pratt_check 2689 19 13 [2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_7]

private theorem certPrime_2729 : Nat.Prime 2729 := by
  apply pratt_check 2729 3 13 [2, 2, 2, 11, 31] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_31]

private theorem certPrime_2741 : Nat.Prime 2741 := by
  apply pratt_check 2741 2 13 [2, 2, 5, 137] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_137]

private theorem certPrime_2749 : Nat.Prime 2749 := by
  apply pratt_check 2749 6 13 [2, 2, 3, 229] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_229]

private theorem certPrime_2999 : Nat.Prime 2999 := by
  apply pratt_check 2999 17 13 [2, 1499] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1499]

private theorem certPrime_3011 : Nat.Prime 3011 := by
  apply pratt_check 3011 2 13 [2, 5, 7, 43] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_7, certPrime_43]

private theorem certPrime_3023 : Nat.Prime 3023 := by
  apply pratt_check 3023 5 13 [2, 1511] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1511]

private theorem certPrime_3041 : Nat.Prime 3041 := by
  apply pratt_check 3041 3 13 [2, 2, 2, 2, 2, 5, 19] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_19]

private theorem certPrime_3217 : Nat.Prime 3217 := by
  apply pratt_check 3217 5 13 [2, 2, 2, 2, 3, 67] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_67]

private theorem certPrime_3323 : Nat.Prime 3323 := by
  apply pratt_check 3323 2 13 [2, 11, 151] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_151]

private theorem certPrime_3359 : Nat.Prime 3359 := by
  apply pratt_check 3359 11 13 [2, 23, 73] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_23, certPrime_73]

private theorem certPrime_3371 : Nat.Prime 3371 := by
  apply pratt_check 3371 2 13 [2, 5, 337] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_337]

private theorem certPrime_3449 : Nat.Prime 3449 := by
  apply pratt_check 3449 3 13 [2, 2, 2, 431] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_431]

private theorem certPrime_3517 : Nat.Prime 3517 := by
  apply pratt_check 3517 2 13 [2, 2, 3, 293] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_293]

private theorem certPrime_3851 : Nat.Prime 3851 := by
  apply pratt_check 3851 2 13 [2, 5, 5, 7, 11] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_7, certPrime_11]

private theorem certPrime_3917 : Nat.Prime 3917 := by
  apply pratt_check 3917 2 13 [2, 2, 11, 89] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_89]

private theorem certPrime_4079 : Nat.Prime 4079 := by
  apply pratt_check 4079 11 13 [2, 2039] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_2039]

private theorem certPrime_4157 : Nat.Prime 4157 := by
  apply pratt_check 4157 2 14 [2, 2, 1039] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1039]

private theorem certPrime_4177 : Nat.Prime 4177 := by
  apply pratt_check 4177 5 14 [2, 2, 2, 2, 3, 3, 29] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_29]

private theorem certPrime_4201 : Nat.Prime 4201 := by
  apply pratt_check 4201 11 14 [2, 2, 2, 3, 5, 5, 7] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7]

private theorem certPrime_4421 : Nat.Prime 4421 := by
  apply pratt_check 4421 3 14 [2, 2, 5, 13, 17] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_13, certPrime_17]

private theorem certPrime_4721 : Nat.Prime 4721 := by
  apply pratt_check 4721 6 14 [2, 2, 2, 2, 5, 59] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_59]

private theorem certPrime_5039 : Nat.Prime 5039 := by
  apply pratt_check 5039 11 14 [2, 11, 229] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_229]

private theorem certPrime_5113 : Nat.Prime 5113 := by
  apply pratt_check 5113 19 14 [2, 2, 2, 3, 3, 71] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_71]

private theorem certPrime_5483 : Nat.Prime 5483 := by
  apply pratt_check 5483 2 14 [2, 2741] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_2741]

private theorem certPrime_5783 : Nat.Prime 5783 := by
  apply pratt_check 5783 7 14 [2, 7, 7, 59] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_59]

private theorem certPrime_5953 : Nat.Prime 5953 := by
  apply pratt_check 5953 7 14 [2, 2, 2, 2, 2, 2, 3, 31] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_31]

private theorem certPrime_6529 : Nat.Prime 6529 := by
  apply pratt_check 6529 7 14 [2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_17]

private theorem certPrime_6719 : Nat.Prime 6719 := by
  apply pratt_check 6719 11 14 [2, 3359] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3359]

private theorem certPrime_6823 : Nat.Prime 6823 := by
  apply pratt_check 6823 3 14 [2, 3, 3, 379] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_379]

private theorem certPrime_7349 : Nat.Prime 7349 := by
  apply pratt_check 7349 2 14 [2, 2, 11, 167] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_167]

private theorem certPrime_7853 : Nat.Prime 7853 := by
  apply pratt_check 7853 2 14 [2, 2, 13, 151] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_13, certPrime_151]

private theorem certPrime_7919 : Nat.Prime 7919 := by
  apply pratt_check 7919 7 14 [2, 37, 107] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_37, certPrime_107]

private theorem certPrime_8161 : Nat.Prime 8161 := by
  apply pratt_check 8161 7 14 [2, 2, 2, 2, 2, 3, 5, 17] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_17]

private theorem certPrime_8831 : Nat.Prime 8831 := by
  apply pratt_check 8831 7 15 [2, 5, 883] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_883]

private theorem certPrime_9901 : Nat.Prime 9901 := by
  apply pratt_check 9901 2 15 [2, 2, 3, 3, 5, 5, 11] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_11]

private theorem certPrime_11299 : Nat.Prime 11299 := by
  apply pratt_check 11299 3 15 [2, 3, 7, 269] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_7, certPrime_269]

private theorem certPrime_12011 : Nat.Prime 12011 := by
  apply pratt_check 12011 2 15 [2, 5, 1201] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_1201]

private theorem certPrime_13577 : Nat.Prime 13577 := by
  apply pratt_check 13577 3 15 [2, 2, 2, 1697] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1697]

private theorem certPrime_16477 : Nat.Prime 16477 := by
  apply pratt_check 16477 2 16 [2, 2, 3, 1373] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_1373]

private theorem certPrime_17159 : Nat.Prime 17159 := by
  apply pratt_check 17159 7 16 [2, 23, 373] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_23, certPrime_373]

private theorem certPrime_19541 : Nat.Prime 19541 := by
  apply pratt_check 19541 2 16 [2, 2, 5, 977] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_977]

private theorem certPrime_21521 : Nat.Prime 21521 := by
  apply pratt_check 21521 3 16 [2, 2, 2, 2, 5, 269] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_269]

private theorem certPrime_23131 : Nat.Prime 23131 := by
  apply pratt_check 23131 3 16 [2, 3, 3, 5, 257] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_257]

private theorem certPrime_24023 : Nat.Prime 24023 := by
  apply pratt_check 24023 5 16 [2, 12011] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_12011]

private theorem certPrime_24359 : Nat.Prime 24359 := by
  apply pratt_check 24359 11 16 [2, 19, 641] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_19, certPrime_641]

private theorem certPrime_24749 : Nat.Prime 24749 := by
  apply pratt_check 24749 2 16 [2, 2, 23, 269] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_23, certPrime_269]

private theorem certPrime_25903 : Nat.Prime 25903 := by
  apply pratt_check 25903 5 16 [2, 3, 3, 1439] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_1439]

private theorem certPrime_28559 : Nat.Prime 28559 := by
  apply pratt_check 28559 11 16 [2, 109, 131] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_109, certPrime_131]

private theorem certPrime_34897 : Nat.Prime 34897 := by
  apply pratt_check 34897 5 17 [2, 2, 2, 2, 3, 727] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_727]

private theorem certPrime_35983 : Nat.Prime 35983 := by
  apply pratt_check 35983 3 17 [2, 3, 3, 1999] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_1999]

private theorem certPrime_40151 : Nat.Prime 40151 := by
  apply pratt_check 40151 11 17 [2, 5, 5, 11, 73] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_11, certPrime_73]

private theorem certPrime_46523 : Nat.Prime 46523 := by
  apply pratt_check 46523 5 17 [2, 7, 3323] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_3323]

private theorem certPrime_48679 : Nat.Prime 48679 := by
  apply pratt_check 48679 3 17 [2, 3, 7, 19, 61] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_7, certPrime_19, certPrime_61]

private theorem certPrime_49499 : Nat.Prime 49499 := by
  apply pratt_check 49499 2 17 [2, 24749] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_24749]

private theorem certPrime_50423 : Nat.Prime 50423 := by
  apply pratt_check 50423 5 17 [2, 17, 1483] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_17, certPrime_1483]

private theorem certPrime_50741 : Nat.Prime 50741 := by
  apply pratt_check 50741 2 17 [2, 2, 5, 43, 59] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_43, certPrime_59]

private theorem certPrime_53269 : Nat.Prime 53269 := by
  apply pratt_check 53269 7 17 [2, 2, 3, 23, 193] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_23, certPrime_193]

private theorem certPrime_55439 : Nat.Prime 55439 := by
  apply pratt_check 55439 13 17 [2, 53, 523] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_53, certPrime_523]

private theorem certPrime_57119 : Nat.Prime 57119 := by
  apply pratt_check 57119 19 17 [2, 28559] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_28559]

private theorem certPrime_62987 : Nat.Prime 62987 := by
  apply pratt_check 62987 2 17 [2, 7, 11, 409] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_11, certPrime_409]

private theorem certPrime_71143 : Nat.Prime 71143 := by
  apply pratt_check 71143 6 18 [2, 3, 71, 167] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_71, certPrime_167]

private theorem certPrime_71437 : Nat.Prime 71437 := by
  apply pratt_check 71437 2 18 [2, 2, 3, 5953] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5953]

private theorem certPrime_72313 : Nat.Prime 72313 := by
  apply pratt_check 72313 5 18 [2, 2, 2, 3, 23, 131] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_23, certPrime_131]

private theorem certPrime_81611 : Nat.Prime 81611 := by
  apply pratt_check 81611 2 18 [2, 5, 8161] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_8161]

private theorem certPrime_82651 : Nat.Prime 82651 := by
  apply pratt_check 82651 2 18 [2, 3, 5, 5, 19, 29] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_19, certPrime_29]

private theorem certPrime_85469 : Nat.Prime 85469 := by
  apply pratt_check 85469 3 18 [2, 2, 23, 929] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_23, certPrime_929]

private theorem certPrime_93497 : Nat.Prime 93497 := by
  apply pratt_check 93497 3 18 [2, 2, 2, 13, 29, 31] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_13, certPrime_29, certPrime_31]

private theorem certPrime_103613 : Nat.Prime 103613 := by
  apply pratt_check 103613 2 18 [2, 2, 25903] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_25903]

private theorem certPrime_108943 : Nat.Prime 108943 := by
  apply pratt_check 108943 3 18 [2, 3, 67, 271] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_67, certPrime_271]

private theorem certPrime_125131 : Nat.Prime 125131 := by
  apply pratt_check 125131 2 18 [2, 3, 5, 43, 97] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_43, certPrime_97]

private theorem certPrime_138793 : Nat.Prime 138793 := by
  apply pratt_check 138793 5 19 [2, 2, 2, 3, 5783] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5783]

private theorem certPrime_142231 : Nat.Prime 142231 := by
  apply pratt_check 142231 11 19 [2, 3, 5, 11, 431] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_11, certPrime_431]

private theorem certPrime_148517 : Nat.Prime 148517 := by
  apply pratt_check 148517 2 19 [2, 2, 107, 347] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_107, certPrime_347]

private theorem certPrime_154439 : Nat.Prime 154439 := by
  apply pratt_check 154439 19 19 [2, 37, 2087] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_37, certPrime_2087]

private theorem certPrime_155891 : Nat.Prime 155891 := by
  apply pratt_check 155891 6 19 [2, 5, 7, 17, 131] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_7, certPrime_17, certPrime_131]

private theorem certPrime_169339 : Nat.Prime 169339 := by
  apply pratt_check 169339 2 19 [2, 3, 13, 13, 167] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_13, certPrime_167]

private theorem certPrime_181439 : Nat.Prime 181439 := by
  apply pratt_check 181439 11 19 [2, 83, 1093] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_83, certPrime_1093]

private theorem certPrime_226201 : Nat.Prime 226201 := by
  apply pratt_check 226201 7 19 [2, 2, 2, 3, 5, 5, 13, 29] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_13, certPrime_29]

private theorem certPrime_226663 : Nat.Prime 226663 := by
  apply pratt_check 226663 3 19 [2, 3, 37, 1021] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_37, certPrime_1021]

private theorem certPrime_233747 : Nat.Prime 233747 := by
  apply pratt_check 233747 2 19 [2, 73, 1601] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_73, certPrime_1601]

private theorem certPrime_255149 : Nat.Prime 255149 := by
  apply pratt_check 255149 2 19 [2, 2, 227, 281] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_227, certPrime_281]

private theorem certPrime_318313 : Nat.Prime 318313 := by
  apply pratt_check 318313 5 20 [2, 2, 2, 3, 3, 4421] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_4421]

private theorem certPrime_349211 : Nat.Prime 349211 := by
  apply pratt_check 349211 2 20 [2, 5, 47, 743] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_47, certPrime_743]

private theorem certPrime_375083 : Nat.Prime 375083 := by
  apply pratt_check 375083 2 20 [2, 167, 1123] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_167, certPrime_1123]

private theorem certPrime_431797 : Nat.Prime 431797 := by
  apply pratt_check 431797 5 20 [2, 2, 3, 35983] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_35983]

private theorem certPrime_439141 : Nat.Prime 439141 := by
  apply pratt_check 439141 2 20 [2, 2, 3, 5, 13, 563] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_13, certPrime_563]

private theorem certPrime_495821 : Nat.Prime 495821 := by
  apply pratt_check 495821 2 20 [2, 2, 5, 13, 1907] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_13, certPrime_1907]

private theorem certPrime_510299 : Nat.Prime 510299 := by
  apply pratt_check 510299 2 20 [2, 255149] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_255149]

private theorem certPrime_576313 : Nat.Prime 576313 := by
  apply pratt_check 576313 7 21 [2, 2, 2, 3, 11, 37, 59] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_11, certPrime_37, certPrime_59]

private theorem certPrime_582727 : Nat.Prime 582727 := by
  apply pratt_check 582727 5 21 [2, 3, 17, 29, 197] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_17, certPrime_29, certPrime_197]

private theorem certPrime_598867 : Nat.Prime 598867 := by
  apply pratt_check 598867 2 21 [2, 3, 151, 661] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_151, certPrime_661]

private theorem certPrime_607549 : Nat.Prime 607549 := by
  apply pratt_check 607549 11 21 [2, 2, 3, 197, 257] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_197, certPrime_257]

private theorem certPrime_665279 : Nat.Prime 665279 := by
  apply pratt_check 665279 23 21 [2, 17, 17, 1151] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_17, certPrime_1151]

private theorem certPrime_670001 : Nat.Prime 670001 := by
  apply pratt_check 670001 3 21 [2, 2, 2, 2, 5, 5, 5, 5, 67] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_67]

private theorem certPrime_742559 : Nat.Prime 742559 := by
  apply pratt_check 742559 11 21 [2, 19, 19541] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_19, certPrime_19541]

private theorem certPrime_1510259 : Nat.Prime 1510259 := by
  apply pratt_check 1510259 2 22 [2, 31, 24359] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_31, certPrime_24359]

private theorem certPrime_1779403 : Nat.Prime 1779403 := by
  apply pratt_check 1779403 3 22 [2, 3, 71, 4177] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_71, certPrime_4177]

private theorem certPrime_1947683 : Nat.Prime 1947683 := by
  apply pratt_check 1947683 2 22 [2, 11, 223, 397] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_223, certPrime_397]

private theorem certPrime_2220311 : Nat.Prime 2220311 := by
  apply pratt_check 2220311 11 23 [2, 5, 239, 929] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_239, certPrime_929]

private theorem certPrime_2470031 : Nat.Prime 2470031 := by
  apply pratt_check 2470031 7 23 [2, 5, 139, 1777] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_139, certPrime_1777]

private theorem certPrime_2491453 : Nat.Prime 2491453 := by
  apply pratt_check 2491453 5 23 [2, 2, 3, 3, 3, 17, 23, 59] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_17, certPrime_23, certPrime_59]

private theorem certPrime_3326399 : Nat.Prime 3326399 := by
  apply pratt_check 3326399 13 23 [2, 23, 72313] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_23, certPrime_72313]

private theorem certPrime_3593203 : Nat.Prime 3593203 := by
  apply pratt_check 3593203 5 23 [2, 3, 598867] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_598867]

private theorem certPrime_3991679 : Nat.Prime 3991679 := by
  apply pratt_check 3991679 17 23 [2, 41, 48679] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_41, certPrime_48679]

private theorem certPrime_4345741 : Nat.Prime 4345741 := by
  apply pratt_check 4345741 17 24 [2, 2, 3, 3, 5, 7, 3449] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_3449]

private theorem certPrime_4391411 : Nat.Prime 4391411 := by
  apply pratt_check 4391411 2 24 [2, 5, 439141] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_439141]

private theorem certPrime_4518883 : Nat.Prime 4518883 := by
  apply pratt_check 4518883 2 24 [2, 3, 3, 3, 67, 1249] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_67, certPrime_1249]

private theorem certPrime_4606001 : Nat.Prime 4606001 := by
  apply pratt_check 4606001 3 24 [2, 2, 2, 2, 5, 5, 5, 7, 7, 47] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_7, certPrime_47]

private theorem certPrime_5367577 : Nat.Prime 5367577 := by
  apply pratt_check 5367577 5 24 [2, 2, 2, 3, 19, 79, 149] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_19, certPrime_79, certPrime_149]

private theorem certPrime_6652799 : Nat.Prime 6652799 := by
  apply pratt_check 6652799 19 24 [2, 3326399] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3326399]

private theorem certPrime_8002193 : Nat.Prime 8002193 := by
  apply pratt_check 8002193 5 24 [2, 2, 2, 2, 11, 19, 2393] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_19, certPrime_2393]

private theorem certPrime_8910719 : Nat.Prime 8910719 := by
  apply pratt_check 8910719 11 25 [2, 43, 103613] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_43, certPrime_103613]

private theorem certPrime_9976063 : Nat.Prime 9976063 := by
  apply pratt_check 9976063 3 25 [2, 3, 61, 97, 281] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_61, certPrime_97, certPrime_281]

private theorem certPrime_13366079 : Nat.Prime 13366079 := by
  apply pratt_check 13366079 11 25 [2, 11, 607549] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_607549]

private theorem certPrime_14948719 : Nat.Prime 14948719 := by
  apply pratt_check 14948719 6 25 [2, 3, 2491453] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_2491453]

private theorem certPrime_32432399 : Nat.Prime 32432399 := by
  apply pratt_check 32432399 17 26 [2, 227, 71437] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_227, certPrime_71437]

private theorem certPrime_121080959 : Nat.Prime 121080959 := by
  apply pratt_check 121080959 17 28 [2, 19, 467, 6823] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_19, certPrime_467, certPrime_6823]

private theorem certPrime_171557173 : Nat.Prime 171557173 := by
  apply pratt_check 171557173 11 29 [2, 2, 3, 3, 2027, 2351] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_2027, certPrime_2351]

private theorem certPrime_180418649 : Nat.Prime 180418649 := by
  apply pratt_check 180418649 3 29 [2, 2, 2, 317, 71143] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_317, certPrime_71143]

private theorem certPrime_431575699 : Nat.Prime 431575699 := by
  apply pratt_check 431575699 10 30 [2, 3, 97, 347, 2137] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_97, certPrime_347, certPrime_2137]

private theorem certPrime_478749547 : Nat.Prime 478749547 := by
  apply pratt_check 478749547 3 30 [2, 3, 3, 11, 17, 142231] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_11, certPrime_17, certPrime_142231]

private theorem certPrime_479001599 : Nat.Prime 479001599 := by
  apply pratt_check 479001599 13 30 [2, 53, 4518883] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_53, certPrime_4518883]

private theorem certPrime_980179199 : Nat.Prime 980179199 := by
  apply pratt_check 980179199 19 31 [2, 9901, 49499] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_9901, certPrime_49499]

private theorem certPrime_1241047169 : Nat.Prime 1241047169 := by
  apply pratt_check 1241047169 3 32 [2, 2, 2, 2, 2, 2, 2, 19, 510299] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_19, certPrime_510299]

private theorem certPrime_1816214399 : Nat.Prime 1816214399 := by
  apply pratt_check 1816214399 29 32 [2, 409, 2220311] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_409, certPrime_2220311]

private theorem certPrime_1852229983 : Nat.Prime 1852229983 := by
  apply pratt_check 1852229983 5 32 [2, 3, 1823, 169339] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_1823, certPrime_169339]

private theorem certPrime_4208322623 : Nat.Prime 4208322623 := by
  apply pratt_check 4208322623 5 33 [2, 7, 3517, 85469] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_7, certPrime_3517, certPrime_85469]

private theorem certPrime_6051575951 : Nat.Prime 6051575951 := by
  apply pratt_check 6051575951 7 34 [2, 5, 5, 7, 7, 2470031] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_5, certPrime_7, certPrime_2470031]

private theorem certPrime_6381188161 : Nat.Prime 6381188161 := by
  apply pratt_check 6381188161 7 34 [2, 2, 2, 2, 2, 2, 3, 5, 131, 50741] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_131, certPrime_50741]

private theorem certPrime_6880233439 : Nat.Prime 6880233439 := by
  apply pratt_check 6880233439 3 34 [2, 3, 3, 13, 17, 631, 2741] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_13, certPrime_17, certPrime_631, certPrime_2741]

private theorem certPrime_10739354713 : Nat.Prime 10739354713 := by
  apply pratt_check 10739354713 5 35 [2, 2, 2, 3, 5483, 81611] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5483, certPrime_81611]

private theorem certPrime_12700098599 : Nat.Prime 12700098599 := by
  apply pratt_check 12700098599 11 35 [2, 11, 19, 2689, 11299] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_11, certPrime_19, certPrime_2689, certPrime_11299]

private theorem certPrime_14529715199 : Nat.Prime 14529715199 := by
  apply pratt_check 14529715199 17 35 [2, 29, 787, 318313] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_29, certPrime_787, certPrime_318313]

private theorem certPrime_21635488327 : Nat.Prime 21635488327 := by
  apply pratt_check 21635488327 3 36 [2, 3, 23131, 155891] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_23131, certPrime_155891]

private theorem certPrime_54486431999 : Nat.Prime 54486431999 := by
  apply pratt_check 54486431999 19 37 [2, 151, 180418649] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_151, certPrime_180418649]

private theorem certPrime_87178291199 : Nat.Prime 87178291199 := by
  apply pratt_check 87178291199 17 38 [2, 101, 431575699] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_101, certPrime_431575699]

private theorem certPrime_174356582399 : Nat.Prime 174356582399 := by
  apply pratt_check 174356582399 37 39 [2, 87178291199] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_87178291199]

private theorem certPrime_191435644831 : Nat.Prime 191435644831 := by
  apply pratt_check 191435644831 6 39 [2, 3, 5, 6381188161] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_6381188161]

private theorem certPrime_240763150787 : Nat.Prime 240763150787 := by
  apply pratt_check 240763150787 2 39 [2, 97, 1241047169] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_97, certPrime_1241047169]

private theorem certPrime_256443711677 : Nat.Prime 256443711677 := by
  apply pratt_check 256443711677 2 39 [2, 2, 31, 449, 4606001] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_31, certPrime_449, certPrime_4606001]

private theorem certPrime_302626853173 : Nat.Prime 302626853173 := by
  apply pratt_check 302626853173 2 40 [2, 2, 3, 3, 7, 7, 171557173] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_7, certPrime_171557173]

private theorem certPrime_435594890851 : Nat.Prime 435594890851 := by
  apply pratt_check 435594890851 2 40 [2, 3, 5, 5, 7, 7, 7, 61, 138793] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_61, certPrime_138793]

private theorem certPrime_494010316799 : Nat.Prime 494010316799 := by
  apply pratt_check 494010316799 23 40 [2, 23, 10739354713] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_23, certPrime_10739354713]

private theorem certPrime_801097811027 : Nat.Prime 801097811027 := by
  apply pratt_check 801097811027 2 41 [2, 40151, 9976063] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_40151, certPrime_9976063]

private theorem certPrime_1270312243199 : Nat.Prime 1270312243199 := by
  apply pratt_check 1270312243199 47 42 [2, 491, 2609, 495821] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_491, certPrime_2609, certPrime_495821]

private theorem certPrime_1743565823999 : Nat.Prime 1743565823999 := by
  apply pratt_check 1743565823999 17 42 [2, 108943, 8002193] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_108943, certPrime_8002193]

private theorem certPrime_3487131647999 : Nat.Prime 3487131647999 := by
  apply pratt_check 3487131647999 29 43 [2, 1743565823999] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_1743565823999]

private theorem certPrime_59281238015999 : Nat.Prime 59281238015999 := by
  apply pratt_check 59281238015999 23 47 [2, 37, 801097811027] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_37, certPrime_801097811027]

private theorem certPrime_133382785535999 : Nat.Prime 133382785535999 := by
  apply pratt_check 133382785535999 19 48 [2, 277, 240763150787] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_277, certPrime_240763150787]

private theorem certPrime_266765571071999 : Nat.Prime 266765571071999 := by
  apply pratt_check 266765571071999 37 49 [2, 133382785535999] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_133382785535999]

private theorem certPrime_1067062284287999 : Nat.Prime 1067062284287999 := by
  apply pratt_check 1067062284287999 23 51 [2, 41, 43, 302626853173] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [certPrime_2, certPrime_41, certPrime_43, certPrime_302626853173]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_2 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (2:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 2) : checkGap 1 2 d = true := by
  apply certified_pair 1 2 d [] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_3 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (3:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 3) : checkGap 1 3 d = true := by
  apply certified_pair 1 3 d [(5, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_3 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (3:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 3) : checkGap 2 3 d = true := by
  apply certified_pair 2 3 d [(2, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_4 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (4:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 4) : checkGap 1 4 d = true := by
  apply certified_pair 1 4 d [(23, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_23]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_4 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (4:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 4) : checkGap 2 4 d = true := by
  apply certified_pair 2 4 d [(2, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_4 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (4:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 4) : checkGap 3 4 d = true := by
  apply certified_pair 3 4 d [(2, 1), (3, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_5 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (5:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 5) : checkGap 1 5 d = true := by
  apply certified_pair 1 5 d [(7, 1), (17, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_7, certPrime_17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_5 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (5:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 5) : checkGap 2 5 d = true := by
  apply certified_pair 2 5 d [(2, 1), (59, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_59]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_5 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (5:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 5) : checkGap 3 5 d = true := by
  apply certified_pair 3 5 d [(2, 1), (3, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_19]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_5 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (5:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 5) : checkGap 4 5 d = true := by
  apply certified_pair 4 5 d [(2, 5), (3, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_6 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (6:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 6) : checkGap 1 6 d = true := by
  apply certified_pair 1 6 d [(719, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_719]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_6 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (6:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 6) : checkGap 2 6 d = true := by
  apply certified_pair 2 6 d [(2, 1), (359, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_359]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_6 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (6:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 6) : checkGap 3 6 d = true := by
  apply certified_pair 3 6 d [(2, 1), (3, 1), (7, 1), (17, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_7, certPrime_17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_6 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (6:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 6) : checkGap 4 6 d = true := by
  apply certified_pair 4 6 d [(2, 3), (3, 1), (29, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_29]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_6 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (6:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 6) : checkGap 5 6 d = true := by
  apply certified_pair 5 6 d [(2, 3), (3, 1), (5, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_7 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (7:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 7) : checkGap 1 7 d = true := by
  apply certified_pair 1 7 d [(5039, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_5039]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_7 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (7:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 7) : checkGap 2 7 d = true := by
  apply certified_pair 2 7 d [(2, 1), (11, 1), (229, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_11, certPrime_229]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_7 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (7:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 7) : checkGap 3 7 d = true := by
  apply certified_pair 3 7 d [(2, 1), (3, 1), (839, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_839]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_7 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (7:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 7) : checkGap 4 7 d = true := by
  apply certified_pair 4 7 d [(2, 3), (3, 1), (11, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_11, certPrime_19]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_7 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (7:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 7) : checkGap 5 7 d = true := by
  apply certified_pair 5 7 d [(2, 3), (3, 1), (5, 1), (41, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_41]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_7 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (7:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 7) : checkGap 6 7 d = true := by
  apply certified_pair 6 7 d [(2, 5), (3, 3), (5, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 1 8 d = true := by
  apply certified_pair 1 8 d [(23, 1), (1753, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_23, certPrime_1753]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 2 8 d = true := by
  apply certified_pair 2 8 d [(2, 1), (19, 1), (1061, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_19, certPrime_1061]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 3 8 d = true := by
  apply certified_pair 3 8 d [(2, 1), (3, 1), (6719, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_6719]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 4 8 d = true := by
  apply certified_pair 4 8 d [(2, 3), (3, 1), (23, 1), (73, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_23, certPrime_73]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 5 8 d = true := by
  apply certified_pair 5 8 d [(2, 3), (3, 1), (5, 2), (67, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_67]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 6 8 d = true := by
  apply certified_pair 6 8 d [(2, 4), (3, 2), (5, 2), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_8 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (8:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 8) : checkGap 7 8 d = true := by
  apply certified_pair 7 8 d [(2, 4), (3, 2), (5, 1), (7, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 1 9 d = true := by
  apply certified_pair 1 9 d [(11, 2), (2999, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_11, certPrime_2999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 2 9 d = true := by
  apply certified_pair 2 9 d [(2, 1), (181439, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_181439]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 3 9 d = true := by
  apply certified_pair 3 9 d [(2, 1), (3, 1), (197, 1), (307, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_197, certPrime_307]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 4 9 d = true := by
  apply certified_pair 4 9 d [(2, 3), (3, 1), (13, 1), (1163, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_13, certPrime_1163]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 5 9 d = true := by
  apply certified_pair 5 9 d [(2, 3), (3, 1), (5, 1), (3023, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_3023]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 6 9 d = true := by
  apply certified_pair 6 9 d [(2, 4), (3, 2), (5, 1), (503, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_503]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 7 9 d = true := by
  apply certified_pair 7 9 d [(2, 4), (3, 2), (5, 1), (7, 1), (71, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_71]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_9 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (9:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 9) : checkGap 8 9 d = true := by
  apply certified_pair 8 9 d [(2, 10), (3, 2), (5, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 1 10 d = true := by
  apply certified_pair 1 10 d [(29, 1), (125131, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_29, certPrime_125131]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 2 10 d = true := by
  apply certified_pair 2 10 d [(2, 1), (31, 1), (107, 1), (547, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_31, certPrime_107, certPrime_547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 3 10 d = true := by
  apply certified_pair 3 10 d [(2, 1), (3, 1), (13, 1), (46523, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_13, certPrime_46523]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 4 10 d = true := by
  apply certified_pair 4 10 d [(2, 3), (3, 1), (47, 1), (3217, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_47, certPrime_3217]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 5 10 d = true := by
  apply certified_pair 5 10 d [(2, 3), (3, 1), (5, 1), (11, 1), (2749, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_11, certPrime_2749]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 6 10 d = true := by
  apply certified_pair 6 10 d [(2, 4), (3, 2), (5, 1), (5039, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_5039]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 7 10 d = true := by
  apply certified_pair 7 10 d [(2, 4), (3, 2), (5, 1), (7, 1), (719, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_719]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 8 10 d = true := by
  apply certified_pair 8 10 d [(2, 7), (3, 2), (5, 1), (7, 1), (89, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_89]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_10 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (10:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 10) : checkGap 9 10 d = true := by
  apply certified_pair 9 10 d [(2, 7), (3, 6), (5, 1), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 1 11 d = true := by
  apply certified_pair 1 11 d [(13, 1), (17, 1), (23, 1), (7853, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_13, certPrime_17, certPrime_23, certPrime_7853]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 2 11 d = true := by
  apply certified_pair 2 11 d [(2, 1), (113, 1), (347, 1), (509, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_113, certPrime_347, certPrime_509]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 3 11 d = true := by
  apply certified_pair 3 11 d [(2, 1), (3, 1), (6652799, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_6652799]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 4 11 d = true := by
  apply certified_pair 4 11 d [(2, 3), (3, 1), (23, 1), (72313, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_23, certPrime_72313]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 5 11 d = true := by
  apply certified_pair 5 11 d [(2, 3), (3, 1), (5, 1), (17, 2), (1151, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_17, certPrime_1151]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 6 11 d = true := by
  apply certified_pair 6 11 d [(2, 4), (3, 2), (5, 1), (55439, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_55439]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 7 11 d = true := by
  apply certified_pair 7 11 d [(2, 4), (3, 2), (5, 1), (7, 1), (7919, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_7919]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 8 11 d = true := by
  apply certified_pair 8 11 d [(2, 7), (3, 2), (5, 1), (7, 1), (23, 1), (43, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_23, certPrime_43]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 9 11 d = true := by
  apply certified_pair 9 11 d [(2, 7), (3, 4), (5, 1), (7, 1), (109, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_109]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_11 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (11:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 11) : checkGap 10 11 d = true := by
  apply certified_pair 10 11 d [(2, 9), (3, 4), (5, 3), (7, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 1 12 d = true := by
  apply certified_pair 1 12 d [(479001599, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_479001599]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 2 12 d = true := by
  apply certified_pair 2 12 d [(2, 1), (53, 1), (4518883, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_53, certPrime_4518883]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 3 12 d = true := by
  apply certified_pair 3 12 d [(2, 1), (3, 1), (137, 1), (582727, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_137, certPrime_582727]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 4 12 d = true := by
  apply certified_pair 4 12 d [(2, 3), (3, 1), (113, 1), (347, 1), (509, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_113, certPrime_347, certPrime_509]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 5 12 d = true := by
  apply certified_pair 5 12 d [(2, 3), (3, 1), (5, 1), (3991679, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_3991679]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 6 12 d = true := by
  apply certified_pair 6 12 d [(2, 4), (3, 2), (5, 1), (665279, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_665279]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 7 12 d = true := by
  apply certified_pair 7 12 d [(2, 4), (3, 2), (5, 1), (7, 2), (13577, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_13577]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 8 12 d = true := by
  apply certified_pair 8 12 d [(2, 7), (3, 2), (5, 1), (7, 2), (1697, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_1697]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 9 12 d = true := by
  apply certified_pair 9 12 d [(2, 7), (3, 4), (5, 1), (7, 1), (1319, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_1319]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 10 12 d = true := by
  apply certified_pair 10 12 d [(2, 8), (3, 4), (5, 2), (7, 1), (131, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_131]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_12 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (12:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 12) : checkGap 11 12 d = true := by
  apply certified_pair 11 12 d [(2, 8), (3, 4), (5, 2), (7, 1), (11, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 1 13 d = true := by
  apply certified_pair 1 13 d [(1733, 1), (3593203, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_1733, certPrime_3593203]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 2 13 d = true := by
  apply certified_pair 2 13 d [(2, 1), (709, 1), (4391411, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_709, certPrime_4391411]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 3 13 d = true := by
  apply certified_pair 3 13 d [(2, 1), (3, 1), (16477, 1), (62987, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_16477, certPrime_62987]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 4 13 d = true := by
  apply certified_pair 4 13 d [(2, 3), (3, 1), (1747, 1), (148517, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_1747, certPrime_148517]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 5 13 d = true := by
  apply certified_pair 5 13 d [(2, 3), (3, 1), (5, 1), (1487, 1), (34897, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_1487, certPrime_34897]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 6 13 d = true := by
  apply certified_pair 6 13 d [(2, 4), (3, 2), (5, 1), (37, 1), (233747, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_37, certPrime_233747]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 7 13 d = true := by
  apply certified_pair 7 13 d [(2, 4), (3, 2), (5, 1), (7, 1), (43, 1), (59, 1), (487, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_43, certPrime_59, certPrime_487]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 8 13 d = true := by
  apply certified_pair 8 13 d [(2, 7), (3, 2), (5, 1), (7, 1), (154439, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_154439]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 9 13 d = true := by
  apply certified_pair 9 13 d [(2, 7), (3, 4), (5, 1), (7, 1), (17159, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_17159]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 10 13 d = true := by
  apply certified_pair 10 13 d [(2, 8), (3, 4), (5, 3), (7, 4)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 11 13 d = true := by
  apply certified_pair 11 13 d [(2, 8), (3, 4), (5, 3), (7, 1), (11, 1), (31, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_31]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_12_13 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (13:ℕ).factorial-(12:ℕ).factorial) (hlim : d ≤ gapLimit 13) : checkGap 12 13 d = true := by
  apply certified_pair 12 13 d [(2, 12), (3, 6), (5, 2), (7, 1), (11, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 1 14 d = true := by
  apply certified_pair 1 14 d [(87178291199, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_87178291199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 2 14 d = true := by
  apply certified_pair 2 14 d [(2, 1), (101, 1), (431575699, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_101, certPrime_431575699]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 3 14 d = true := by
  apply certified_pair 3 14 d [(2, 1), (3, 1), (14529715199, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_14529715199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 4 14 d = true := by
  apply certified_pair 4 14 d [(2, 3), (3, 1), (71, 1), (619, 1), (82651, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_71, certPrime_619, certPrime_82651]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 5 14 d = true := by
  apply certified_pair 5 14 d [(2, 3), (3, 1), (5, 1), (373, 1), (1947683, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_373, certPrime_1947683]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 6 14 d = true := by
  apply certified_pair 6 14 d [(2, 4), (3, 2), (5, 1), (121080959, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_121080959]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 7 14 d = true := by
  apply certified_pair 7 14 d [(2, 4), (3, 2), (5, 1), (7, 1), (17, 1), (199, 1), (5113, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_17, certPrime_199, certPrime_5113]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 8 14 d = true := by
  apply certified_pair 8 14 d [(2, 7), (3, 2), (5, 1), (7, 1), (1039, 1), (2081, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_1039, certPrime_2081]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 9 14 d = true := by
  apply certified_pair 9 14 d [(2, 7), (3, 4), (5, 1), (7, 1), (79, 1), (3041, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_79, certPrime_3041]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 10 14 d = true := by
  apply certified_pair 10 14 d [(2, 8), (3, 4), (5, 2), (7, 1), (24023, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_24023]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 11 14 d = true := by
  apply certified_pair 11 14 d [(2, 8), (3, 4), (5, 2), (7, 1), (11, 1), (37, 1), (59, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_37, certPrime_59]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_12_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(12:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 12 14 d = true := by
  apply certified_pair 12 14 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (181, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_181]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_13_14 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (14:ℕ).factorial-(13:ℕ).factorial) (hlim : d ≤ gapLimit 14) : checkGap 13 14 d = true := by
  apply certified_pair 13 14 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (13, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 1 15 d = true := by
  apply certified_pair 1 15 d [(17, 1), (31, 2), (53, 1), (1510259, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_17, certPrime_31, certPrime_53, certPrime_1510259]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 2 15 d = true := by
  apply certified_pair 2 15 d [(2, 1), (353, 1), (1852229983, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_353, certPrime_1852229983]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 3 15 d = true := by
  apply certified_pair 3 15 d [(2, 1), (3, 1), (29, 1), (21521, 1), (349211, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_29, certPrime_21521, certPrime_349211]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 4 15 d = true := by
  apply certified_pair 4 15 d [(2, 3), (3, 1), (54486431999, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_54486431999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 5 15 d = true := by
  apply certified_pair 5 15 d [(2, 3), (3, 1), (5, 1), (17, 1), (1709, 1), (375083, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_17, certPrime_1709, certPrime_375083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 6 15 d = true := by
  apply certified_pair 6 15 d [(2, 4), (3, 2), (5, 1), (1816214399, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_1816214399]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 7 15 d = true := by
  apply certified_pair 7 15 d [(2, 4), (3, 2), (5, 1), (7, 1), (1747, 1), (148517, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_1747, certPrime_148517]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 8 15 d = true := by
  apply certified_pair 8 15 d [(2, 7), (3, 2), (5, 1), (7, 1), (32432399, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_32432399]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 9 15 d = true := by
  apply certified_pair 9 15 d [(2, 7), (3, 4), (5, 1), (7, 1), (1069, 1), (3371, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_1069, certPrime_3371]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 10 15 d = true := by
  apply certified_pair 10 15 d [(2, 8), (3, 4), (5, 2), (7, 1), (173, 1), (2083, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_173, certPrime_2083]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 11 15 d = true := by
  apply certified_pair 11 15 d [(2, 8), (3, 4), (5, 2), (7, 1), (11, 1), (17, 1), (41, 1), (47, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_17, certPrime_41, certPrime_47]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_12_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(12:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 12 15 d = true := by
  apply certified_pair 12 15 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (2729, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_2729]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_13_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(13:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 13 15 d = true := by
  apply certified_pair 13 15 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 2), (13, 1), (19, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_19]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_14_15 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (15:ℕ).factorial-(14:ℕ).factorial) (hlim : d ≤ gapLimit 15) : checkGap 14 15 d = true := by
  apply certified_pair 14 15 d [(2, 12), (3, 5), (5, 2), (7, 3), (11, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 1 16 d = true := by
  apply certified_pair 1 16 d [(3041, 1), (6880233439, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_3041, certPrime_6880233439]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 2 16 d = true := by
  apply certified_pair 2 16 d [(2, 1), (167, 1), (93497, 1), (670001, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_167, certPrime_93497, certPrime_670001]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 3 16 d = true := by
  apply certified_pair 3 16 d [(2, 1), (3, 1), (3487131647999, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_3487131647999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 4 16 d = true := by
  apply certified_pair 4 16 d [(2, 3), (3, 1), (108943, 1), (8002193, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_108943, certPrime_8002193]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 5 16 d = true := by
  apply certified_pair 5 16 d [(2, 3), (3, 1), (5, 1), (174356582399, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_174356582399]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 6 16 d = true := by
  apply certified_pair 6 16 d [(2, 4), (3, 2), (5, 1), (50423, 1), (576313, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_50423, certPrime_576313]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 7 16 d = true := by
  apply certified_pair 7 16 d [(2, 4), (3, 2), (5, 1), (7, 1), (2333, 1), (1779403, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_2333, certPrime_1779403]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 8 16 d = true := by
  apply certified_pair 8 16 d [(2, 7), (3, 2), (5, 1), (7, 1), (47, 2), (61, 1), (3851, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_47, certPrime_61, certPrime_3851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 9 16 d = true := by
  apply certified_pair 9 16 d [(2, 7), (3, 4), (5, 1), (7, 1), (6529, 1), (8831, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_6529, certPrime_8831]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 10 16 d = true := by
  apply certified_pair 10 16 d [(2, 8), (3, 4), (5, 2), (7, 1), (19, 1), (73, 1), (4157, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_19, certPrime_73, certPrime_4157]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 11 16 d = true := by
  apply certified_pair 11 16 d [(2, 8), (3, 4), (5, 2), (7, 1), (11, 1), (263, 1), (1993, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_263, certPrime_1993]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_12_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(12:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 12 16 d = true := by
  apply certified_pair 12 16 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (31, 1), (1409, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_31, certPrime_1409]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_13_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(13:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 13 16 d = true := by
  apply certified_pair 13 16 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (13, 1), (3359, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_3359]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_14_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(14:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 14 16 d = true := by
  apply certified_pair 14 16 d [(2, 11), (3, 5), (5, 2), (7, 2), (11, 1), (13, 1), (239, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_239]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_15_16 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (16:ℕ).factorial-(15:ℕ).factorial) (hlim : d ≤ gapLimit 16) : checkGap 15 16 d = true := by
  apply certified_pair 15 16 d [(2, 11), (3, 7), (5, 4), (7, 2), (11, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 1 17 d = true := by
  apply certified_pair 1 17 d [(19, 1), (73, 1), (256443711677, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_19, certPrime_73, certPrime_256443711677]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 2 17 d = true := by
  apply certified_pair 2 17 d [(2, 1), (929, 1), (191435644831, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_929, certPrime_191435644831]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 3 17 d = true := by
  apply certified_pair 3 17 d [(2, 1), (3, 1), (59281238015999, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_59281238015999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 4 17 d = true := by
  apply certified_pair 4 17 d [(2, 3), (3, 1), (31, 1), (79, 1), (6051575951, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_31, certPrime_79, certPrime_6051575951]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 5 17 d = true := by
  apply certified_pair 5 17 d [(2, 3), (3, 1), (5, 1), (137, 1), (21635488327, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_137, certPrime_21635488327]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 6 17 d = true := by
  apply certified_pair 6 17 d [(2, 4), (3, 2), (5, 1), (494010316799, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_494010316799]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 7 17 d = true := by
  apply certified_pair 7 17 d [(2, 4), (3, 2), (5, 1), (7, 1), (4721, 1), (14948719, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_4721, certPrime_14948719]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 8 17 d = true := by
  apply certified_pair 8 17 d [(2, 7), (3, 2), (5, 1), (7, 1), (59, 1), (661, 1), (226201, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_59, certPrime_661, certPrime_226201]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 9 17 d = true := by
  apply certified_pair 9 17 d [(2, 7), (3, 4), (5, 1), (7, 1), (980179199, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_980179199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 10 17 d = true := by
  apply certified_pair 10 17 d [(2, 8), (3, 4), (5, 2), (7, 1), (227, 1), (431797, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_227, certPrime_431797]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 11 17 d = true := by
  apply certified_pair 11 17 d [(2, 8), (3, 4), (5, 2), (7, 1), (11, 1), (8910719, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_8910719]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_12_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(12:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 12 17 d = true := by
  apply certified_pair 12 17 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (742559, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_742559]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_13_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(13:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 13 17 d = true := by
  apply certified_pair 13 17 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (13, 1), (57119, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_57119]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_14_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(14:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 14 17 d = true := by
  apply certified_pair 14 17 d [(2, 11), (3, 5), (5, 2), (7, 2), (11, 1), (13, 1), (4079, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_4079]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_15_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(15:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 15 17 d = true := by
  apply certified_pair 15 17 d [(2, 11), (3, 6), (5, 3), (7, 2), (11, 1), (13, 1), (271, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_271]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_16_17 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (17:ℕ).factorial-(16:ℕ).factorial) (hlim : d ≤ gapLimit 17) : checkGap 16 17 d = true := by
  apply certified_pair 16 17 d [(2, 19), (3, 6), (5, 3), (7, 2), (11, 1), (13, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_1_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(1:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 1 18 d = true := by
  apply certified_pair 1 18 d [(59, 1), (226663, 1), (478749547, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_59, certPrime_226663, certPrime_478749547]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_2_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(2:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 2 18 d = true := by
  apply certified_pair 2 18 d [(2, 1), (7349, 1), (435594890851, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_7349, certPrime_435594890851]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_3_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(3:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 3 18 d = true := by
  apply certified_pair 3 18 d [(2, 1), (3, 1), (1067062284287999, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_1067062284287999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_4_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(4:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 4 18 d = true := by
  apply certified_pair 4 18 d [(2, 3), (3, 1), (266765571071999, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_266765571071999]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_5_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(5:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 5 18 d = true := by
  apply certified_pair 5 18 d [(2, 3), (3, 1), (5, 1), (4201, 1), (12700098599, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_4201, certPrime_12700098599]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_6_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(6:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 6 18 d = true := by
  apply certified_pair 6 18 d [(2, 4), (3, 2), (5, 1), (2113, 1), (4208322623, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_2113, certPrime_4208322623]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_7_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(7:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 7 18 d = true := by
  apply certified_pair 7 18 d [(2, 4), (3, 2), (5, 1), (7, 1), (1270312243199, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_1270312243199]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_8_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(8:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 8 18 d = true := by
  apply certified_pair 8 18 d [(2, 7), (3, 2), (5, 1), (7, 1), (61, 1), (599, 1), (4345741, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_61, certPrime_599, certPrime_4345741]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_9_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(9:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 9 18 d = true := by
  apply certified_pair 9 18 d [(2, 7), (3, 4), (5, 1), (7, 1), (19, 1), (173, 1), (5367577, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_19, certPrime_173, certPrime_5367577]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_10_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(10:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 10 18 d = true := by
  apply certified_pair 10 18 d [(2, 8), (3, 4), (5, 2), (7, 1), (149, 1), (3023, 1), (3917, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_149, certPrime_3023, certPrime_3917]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_11_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(11:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 11 18 d = true := by
  apply certified_pair 11 18 d [(2, 8), (3, 4), (5, 2), (7, 1), (11, 1), (3011, 1), (53269, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_3011, certPrime_53269]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_12_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(12:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 12 18 d = true := by
  apply certified_pair 12 18 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 1), (13366079, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13366079]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_13_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(13:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 13 18 d = true := by
  apply certified_pair 13 18 d [(2, 10), (3, 5), (5, 2), (7, 1), (11, 2), (13, 1), (151, 1), (619, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_151, certPrime_619]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_14_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(14:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 14 18 d = true := by
  apply certified_pair 14 18 d [(2, 11), (3, 5), (5, 2), (7, 2), (11, 1), (13, 1), (23, 1), (31, 1), (103, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_23, certPrime_31, certPrime_103]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_15_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(15:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 15 18 d = true := by
  apply certified_pair 15 18 d [(2, 11), (3, 6), (5, 4), (7, 2), (11, 2), (13, 1), (89, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_89]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_16_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(16:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 16 18 d = true := by
  apply certified_pair 16 18 d [(2, 15), (3, 6), (5, 4), (7, 2), (11, 1), (13, 1), (61, 1)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkedPair_17_18 (d : ℕ) (hd : 0 < d)
    (hdvd : d ∣ (18:ℕ).factorial-(17:ℕ).factorial) (hlim : d ≤ gapLimit 18) : checkGap 17 18 d = true := by
  apply certified_pair 17 18 d [(2, 15), (3, 6), (5, 3), (7, 2), (11, 1), (13, 1), (17, 2)] ?_ (by decide +kernel) (by decide +kernel) hd hdvd hlim
  simp [certPrime_2, certPrime_3, certPrime_5, certPrime_7, certPrime_11, certPrime_13, certPrime_17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_later_bounded (i j d : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hjlo : 2 ≤ j) (hjhi : j ≤ 18) (hd : 0 < d)
    (hdvd : d ∣ j.factorial-i.factorial) (hlim : d ≤ gapLimit j) : checkGap i j d = true := by
  interval_cases j

  · interval_cases i

    · exact checkedPair_1_2 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_3 d hd hdvd hlim

    · exact checkedPair_2_3 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_4 d hd hdvd hlim

    · exact checkedPair_2_4 d hd hdvd hlim

    · exact checkedPair_3_4 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_5 d hd hdvd hlim

    · exact checkedPair_2_5 d hd hdvd hlim

    · exact checkedPair_3_5 d hd hdvd hlim

    · exact checkedPair_4_5 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_6 d hd hdvd hlim

    · exact checkedPair_2_6 d hd hdvd hlim

    · exact checkedPair_3_6 d hd hdvd hlim

    · exact checkedPair_4_6 d hd hdvd hlim

    · exact checkedPair_5_6 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_7 d hd hdvd hlim

    · exact checkedPair_2_7 d hd hdvd hlim

    · exact checkedPair_3_7 d hd hdvd hlim

    · exact checkedPair_4_7 d hd hdvd hlim

    · exact checkedPair_5_7 d hd hdvd hlim

    · exact checkedPair_6_7 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_8 d hd hdvd hlim

    · exact checkedPair_2_8 d hd hdvd hlim

    · exact checkedPair_3_8 d hd hdvd hlim

    · exact checkedPair_4_8 d hd hdvd hlim

    · exact checkedPair_5_8 d hd hdvd hlim

    · exact checkedPair_6_8 d hd hdvd hlim

    · exact checkedPair_7_8 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_9 d hd hdvd hlim

    · exact checkedPair_2_9 d hd hdvd hlim

    · exact checkedPair_3_9 d hd hdvd hlim

    · exact checkedPair_4_9 d hd hdvd hlim

    · exact checkedPair_5_9 d hd hdvd hlim

    · exact checkedPair_6_9 d hd hdvd hlim

    · exact checkedPair_7_9 d hd hdvd hlim

    · exact checkedPair_8_9 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_10 d hd hdvd hlim

    · exact checkedPair_2_10 d hd hdvd hlim

    · exact checkedPair_3_10 d hd hdvd hlim

    · exact checkedPair_4_10 d hd hdvd hlim

    · exact checkedPair_5_10 d hd hdvd hlim

    · exact checkedPair_6_10 d hd hdvd hlim

    · exact checkedPair_7_10 d hd hdvd hlim

    · exact checkedPair_8_10 d hd hdvd hlim

    · exact checkedPair_9_10 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_11 d hd hdvd hlim

    · exact checkedPair_2_11 d hd hdvd hlim

    · exact checkedPair_3_11 d hd hdvd hlim

    · exact checkedPair_4_11 d hd hdvd hlim

    · exact checkedPair_5_11 d hd hdvd hlim

    · exact checkedPair_6_11 d hd hdvd hlim

    · exact checkedPair_7_11 d hd hdvd hlim

    · exact checkedPair_8_11 d hd hdvd hlim

    · exact checkedPair_9_11 d hd hdvd hlim

    · exact checkedPair_10_11 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_12 d hd hdvd hlim

    · exact checkedPair_2_12 d hd hdvd hlim

    · exact checkedPair_3_12 d hd hdvd hlim

    · exact checkedPair_4_12 d hd hdvd hlim

    · exact checkedPair_5_12 d hd hdvd hlim

    · exact checkedPair_6_12 d hd hdvd hlim

    · exact checkedPair_7_12 d hd hdvd hlim

    · exact checkedPair_8_12 d hd hdvd hlim

    · exact checkedPair_9_12 d hd hdvd hlim

    · exact checkedPair_10_12 d hd hdvd hlim

    · exact checkedPair_11_12 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_13 d hd hdvd hlim

    · exact checkedPair_2_13 d hd hdvd hlim

    · exact checkedPair_3_13 d hd hdvd hlim

    · exact checkedPair_4_13 d hd hdvd hlim

    · exact checkedPair_5_13 d hd hdvd hlim

    · exact checkedPair_6_13 d hd hdvd hlim

    · exact checkedPair_7_13 d hd hdvd hlim

    · exact checkedPair_8_13 d hd hdvd hlim

    · exact checkedPair_9_13 d hd hdvd hlim

    · exact checkedPair_10_13 d hd hdvd hlim

    · exact checkedPair_11_13 d hd hdvd hlim

    · exact checkedPair_12_13 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_14 d hd hdvd hlim

    · exact checkedPair_2_14 d hd hdvd hlim

    · exact checkedPair_3_14 d hd hdvd hlim

    · exact checkedPair_4_14 d hd hdvd hlim

    · exact checkedPair_5_14 d hd hdvd hlim

    · exact checkedPair_6_14 d hd hdvd hlim

    · exact checkedPair_7_14 d hd hdvd hlim

    · exact checkedPair_8_14 d hd hdvd hlim

    · exact checkedPair_9_14 d hd hdvd hlim

    · exact checkedPair_10_14 d hd hdvd hlim

    · exact checkedPair_11_14 d hd hdvd hlim

    · exact checkedPair_12_14 d hd hdvd hlim

    · exact checkedPair_13_14 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_15 d hd hdvd hlim

    · exact checkedPair_2_15 d hd hdvd hlim

    · exact checkedPair_3_15 d hd hdvd hlim

    · exact checkedPair_4_15 d hd hdvd hlim

    · exact checkedPair_5_15 d hd hdvd hlim

    · exact checkedPair_6_15 d hd hdvd hlim

    · exact checkedPair_7_15 d hd hdvd hlim

    · exact checkedPair_8_15 d hd hdvd hlim

    · exact checkedPair_9_15 d hd hdvd hlim

    · exact checkedPair_10_15 d hd hdvd hlim

    · exact checkedPair_11_15 d hd hdvd hlim

    · exact checkedPair_12_15 d hd hdvd hlim

    · exact checkedPair_13_15 d hd hdvd hlim

    · exact checkedPair_14_15 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_16 d hd hdvd hlim

    · exact checkedPair_2_16 d hd hdvd hlim

    · exact checkedPair_3_16 d hd hdvd hlim

    · exact checkedPair_4_16 d hd hdvd hlim

    · exact checkedPair_5_16 d hd hdvd hlim

    · exact checkedPair_6_16 d hd hdvd hlim

    · exact checkedPair_7_16 d hd hdvd hlim

    · exact checkedPair_8_16 d hd hdvd hlim

    · exact checkedPair_9_16 d hd hdvd hlim

    · exact checkedPair_10_16 d hd hdvd hlim

    · exact checkedPair_11_16 d hd hdvd hlim

    · exact checkedPair_12_16 d hd hdvd hlim

    · exact checkedPair_13_16 d hd hdvd hlim

    · exact checkedPair_14_16 d hd hdvd hlim

    · exact checkedPair_15_16 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_17 d hd hdvd hlim

    · exact checkedPair_2_17 d hd hdvd hlim

    · exact checkedPair_3_17 d hd hdvd hlim

    · exact checkedPair_4_17 d hd hdvd hlim

    · exact checkedPair_5_17 d hd hdvd hlim

    · exact checkedPair_6_17 d hd hdvd hlim

    · exact checkedPair_7_17 d hd hdvd hlim

    · exact checkedPair_8_17 d hd hdvd hlim

    · exact checkedPair_9_17 d hd hdvd hlim

    · exact checkedPair_10_17 d hd hdvd hlim

    · exact checkedPair_11_17 d hd hdvd hlim

    · exact checkedPair_12_17 d hd hdvd hlim

    · exact checkedPair_13_17 d hd hdvd hlim

    · exact checkedPair_14_17 d hd hdvd hlim

    · exact checkedPair_15_17 d hd hdvd hlim

    · exact checkedPair_16_17 d hd hdvd hlim

  · interval_cases i

    · exact checkedPair_1_18 d hd hdvd hlim

    · exact checkedPair_2_18 d hd hdvd hlim

    · exact checkedPair_3_18 d hd hdvd hlim

    · exact checkedPair_4_18 d hd hdvd hlim

    · exact checkedPair_5_18 d hd hdvd hlim

    · exact checkedPair_6_18 d hd hdvd hlim

    · exact checkedPair_7_18 d hd hdvd hlim

    · exact checkedPair_8_18 d hd hdvd hlim

    · exact checkedPair_9_18 d hd hdvd hlim

    · exact checkedPair_10_18 d hd hdvd hlim

    · exact checkedPair_11_18 d hd hdvd hlim

    · exact checkedPair_12_18 d hd hdvd hlim

    · exact checkedPair_13_18 d hd hdvd hlim

    · exact checkedPair_14_18 d hd hdvd hlim

    · exact checkedPair_15_18 d hd hdvd hlim

    · exact checkedPair_16_18 d hd hdvd hlim

    · exact checkedPair_17_18 d hd hdvd hlim



private theorem gap_certificate (i j d : ℕ) (hj : j ≤ 18) (hi : 1 ≤ i) (hij : i < j)
    (hd : 0 < d) (hd' : d ≤ gapLimit j) (hdiv : d ∣ j.factorial-i.factorial)
    (hquot : d ≤ (j.factorial-i.factorial)/d) (hpar : ((j.factorial-i.factorial)/d-d)%2 = 0) :
    (later j (candidate i j d)).length ≤ 1 := by
  have h'' := checked_later_bounded i j d hi hij (by omega) hj hd hdiv hd'
  simpa [checkGap,hi,hij,hd,Nat.mod_eq_zero_of_dvd hdiv,hquot,hpar] using h''

private theorem candidate_exact (i j x y N : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hx : x^2+i.factorial = N) (hy : y^2+j.factorial = N) :
    ∃ d : ℕ, d = x-y ∧ 0 < d ∧ d ≤ j.factorial.sqrt ∧ d ∣ j.factorial-i.factorial ∧
      d ≤ (j.factorial-i.factorial)/d ∧ ((j.factorial-i.factorial)/d-d)%2 = 0 ∧ candidate i j d = N := by
  have hf := Nat.factorial_lt_of_lt hi hij
  have hxy : y < x := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    omega
  let d := x-y
  have hd : 0 < d := by dsimp [d]; omega
  have he : x = y+d := by dsimp [d]; omega
  have hprod : d*(x+y) = j.factorial-i.factorial := by
    have hs : d*(x+y)+i.factorial = j.factorial := by nlinarith only [hx,hy,he,congrArg (fun t : ℕ => t*(x+y)) he]
    omega
  have hdiv : d ∣ j.factorial-i.factorial := ⟨x+y,hprod.symm⟩
  have hq : (j.factorial-i.factorial)/d = x+y := by rw [← hprod, Nat.mul_div_cancel_left _ hd]
  have hdd : d ≤ x+y := by omega
  have hmul := Nat.mul_le_mul_left d hdd
  have hdsq : d ≤ j.factorial.sqrt := by
    apply Nat.le_sqrt.mpr
    omega
  have hquot : d ≤ (j.factorial-i.factorial)/d := by omega
  have hpar : ((j.factorial-i.factorial)/d-d)%2 = 0 := by omega
  have hroot : ((j.factorial-i.factorial)/d-d)/2 = y := by omega
  exact ⟨d,rfl,hd,hdsq,hdiv,hquot,hpar,by simp [candidate,hroot,hy]⟩

private theorem later_mem (j k N z : ℕ) (hjk : j < k) (hk : k < 2*j) (hz : z^2+k.factorial = N) :
    k ∈ later j N := by
  have hf : k.factorial ≤ N := by omega
  have he : N-k.factorial = z*z := by rw [← hz, Nat.add_sub_cancel]; ring
  simp [later, List.mem_range, hk, hjk, hf, he, Nat.sqrt_eq, pow_two]

private theorem no_two_of_length_le_one {xs : List ℕ} (h : xs.length ≤ 1) {k l : ℕ}
    (hk : k ∈ xs) (hl : l ∈ xs) : k = l := by
  cases xs with
  | nil => simp at hk
  | cons a xs =>
    have he : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    simp [he] at hk hl
    omega

private theorem exclude_small_four (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l) (hj : j ≤ 18) (hl : l < 2*j)
    (hx : x^2+i.factorial = N) (hy : y^2+j.factorial = N) (hz : z^2+k.factorial = N) (hw : w^2+l.factorial = N) : False := by
  obtain ⟨d,hd_eq,hd,hdsq,hdiv,hquot,hpar,hN⟩ := candidate_exact i j x y N hi hij hx hy
  have hlim : d ≤ gapLimit j := by rw [hd_eq]; exact gapLimit_bound i j l x y w N hi hij (by omega) hx hy hw
  have hlen := gap_certificate i j d hj hi hij hd hlim hdiv hquot hpar
  rw [hN] at hlen
  have hk' := later_mem j k N z hjk (by omega) hz
  have hl' := later_mem j l N w (by omega) hl hw
  exact (Nat.ne_of_lt hkl) (no_two_of_length_le_one hlen hk' hl')

-- A prime occurring once in the earlier factorial and at least twice in the
-- later one cannot divide either square root of the common representation.
private theorem factorial_prime_once (p i : ℕ) (hp : p.Prime)
    (hpi : p ≤ i) (hip : i < 2*p) : ¬ p^2 ∣ i.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have he : i = p*1+(i-p) := by omega
  have hv : padicValNat p i.factorial = 1 := by
    rw [he, padicValNat_factorial_mul_add 1 (by omega), padicValNat_factorial_mul]
    simp
  intro h
  have hh := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero i)).mp h
  omega

private theorem factorial_prime_twice (p l : ℕ) (hp : p.Prime)
    (hpl : 2*p ≤ l) : p^2 ∣ l.factorial := by
  have h : p ∣ p.factorial := hp.dvd_factorial.mpr le_rfl
  exact (by simpa [pow_two] using (mul_dvd_mul h h : p*p ∣ p.factorial*p.factorial) : p^2 ∣ p.factorial*p.factorial).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add p p).trans (Nat.factorial_dvd_factorial (by omega)))

private theorem prime_avoids_roots (p i l x w N : ℕ) (hp : p.Prime)
    (hpi : p ≤ i) (hip : i < 2*p) (hpl : 2*p ≤ l)
    (hx : x^2+i.factorial=N) (hw : w^2+l.factorial=N) : ¬ p ∣ w := by
  intro hd
  have hl := factorial_prime_twice p l hp hpl
  have hW : p^2 ∣ w^2 := pow_dvd_pow_of_dvd hd 2
  have hN : p^2 ∣ N := hw ▸ dvd_add hW hl
  have hpN : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hN
  have hpi' : p ∣ i.factorial := hp.dvd_factorial.mpr hpi
  have hX : p ∣ x^2 := (Nat.dvd_add_iff_left hpi').mpr (hx ▸ hpN)
  have hx2 : p^2 ∣ x^2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hX) 2
  exact factorial_prime_once p i hp hpi hip ((Nat.dvd_add_iff_right hx2).mpr (hx ▸ hN))

private theorem zero_root_large_index (i l x : ℕ) (hi : 2 ≤ i)
    (hil : 2*i ≤ l) (hx : x^2+i.factorial=l.factorial) : False := by
  obtain ⟨p,hp,hp1,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (i/2) (by omega)
  exact prime_avoids_roots p i l x 0 l.factorial hp (by omega) (by omega) (by omega) hx (by simp) (dvd_zero _)

private theorem zero_root_prime_near_half (p i l x : ℕ) (hp : p.Prime)
    (hpl : 2*p ≤ l) (hi : 1 ≤ i) (hip : i < 2*p)
    (hx : x^2+i.factorial=l.factorial) : False := by
  by_cases h : i=1
  · subst i
    have hl : 4 ∣ l.factorial := (by decide : 4 ∣ (4:ℕ).factorial).trans
      (Nat.factorial_dvd_factorial (by have := hp.two_le; omega))
    have he := Nat.dvd_iff_mod_eq_zero.mp hl
    have hs : (x^2)%4 = 3 := by simp at hx; omega
    have hsq : (x^2)%4 = (x%4)^2%4 := by rw [pow_two,pow_two, Nat.mul_mod]
    rw [hsq] at hs
    have hb := Nat.mod_lt x (by decide : 0<4)
    interval_cases hval : x%4 <;> simp at hs
  by_cases hip' : p ≤ i
  · exact prime_avoids_roots p i l x 0 l.factorial hp hip' hip hpl hx (by simp) (dvd_zero _)
  · exact zero_root_large_index i l x (by omega) (by omega) hx

private theorem exclude_zero_near_double_prime (p i j k l x : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hl : 2*p ≤ l) (hl' : l ≤ 2*p+2)
    (hx : x^2+i.factorial=l.factorial) : False := by
  exact zero_root_prime_near_half p i l x hp hl hi (by omega) hx

-- A general odd valuation obstruction, including roots equal to zero.
private theorem odd_valuation_obstructs (p r A B x w N : ℕ) (hp : p.Prime)
    (ha : p^(2*r+1) ∣ A) (ha' : ¬ p^(2*r+2) ∣ A) (hb : p^(2*r+2) ∣ B)
    (hx : x^2+A=N) (hw : w^2+B=N) : ¬ p^(r+1) ∣ w := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have hW : p^(2*r+2) ∣ w^2 := by
    have h := pow_dvd_pow_of_dvd hd 2
    rw [← pow_mul, show (r+1)*2=2*r+2 by omega] at h
    exact h
  have hN : p^(2*r+2) ∣ N := hw ▸ dvd_add hW hb
  have hN' : p^(2*r+1) ∣ N := (pow_dvd_pow p (by omega)).trans hN
  have hX : p^(2*r+1) ∣ x^2 := (Nat.dvd_add_iff_left ha).mpr (hx ▸ hN')
  have hX' : p^(2*r+2) ∣ x^2 := by
    by_cases hz : x=0
    · simp [hz]
    have hval := (padicValNat_dvd_iff_le (p := p) (pow_ne_zero 2 hz)).mp hX
    rw [padicValNat.pow] at hval
    apply (padicValNat_dvd_iff_le (p := p) (pow_ne_zero 2 hz)).mpr
    rw [padicValNat.pow]
    omega
  exact ha' ((Nat.dvd_add_iff_right hX').mpr (hx ▸ hN))

-- The zero-root case forces the smallest index beyond twice every prime
-- not exceeding half of the largest index.
private theorem zero_root_prime_bound (i l x : ℕ) (hi : 1 ≤ i)
    (hx : x^2+i.factorial=l.factorial) :
    ∀ p : ℕ, p.Prime → 2*p ≤ l → 2*p ≤ i := by
  intro p hp hpl
  by_contra! h
  exact zero_root_prime_near_half p i l x hp hpl hi h hx


-- A prime of odd valuation in an earlier factorial must divide the
-- factorial quotient minus one, not merely avoid dividing the quotient.
private theorem odd_prime_dvd_ratio_sub_one (i l x p : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hil : i < l) (hx : x^2+i.factorial=l.factorial)
    (hodd : padicValNat p i.factorial % 2 = 1) : p ∣ l.factorial/i.factorial-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let q := l.factorial/i.factorial
  have hq : q*i.factorial=l.factorial := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hil.le)
  have hlt := Nat.factorial_lt_of_lt hi hil
  have hq1 : 1 < q := by
    by_contra! h
    have hh := Nat.mul_le_mul_right i.factorial h
    rw [hq,one_mul] at hh
    omega
  have hq' : q*i.factorial=(q-1)*i.factorial+i.factorial := by
    have h := congrArg (fun t : ℕ => t*i.factorial) (show q=(q-1)+1 by omega)
    simpa only [add_mul,one_mul] using h
  have hsq : x^2=i.factorial*(q-1) := by
    rw [mul_comm]
    omega
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
    omega
  have he := congrArg (padicValNat p) hsq
  rw [padicValNat.pow,padicValNat.mul (Nat.factorial_ne_zero i) (by omega)] at he
  have hv : 1 ≤ padicValNat p (q-1) := by omega
  have hd := (padicValNat_dvd_iff_le (p := p) (by omega : q-1 ≠ 0)).mpr hv
  simpa [q] using hd

private theorem ratio_primes_even (i l x p : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hil : i < l) (hx : x^2+i.factorial=l.factorial)
    (hd : p ∣ l.factorial/i.factorial) : padicValNat p i.factorial % 2 = 0 := by
  by_contra! h
  have ho : padicValNat p i.factorial % 2=1 := by omega
  have hdiv := odd_prime_dvd_ratio_sub_one i l x p hp hi hil hx ho
  have hq := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hil.le)
  have hlt := Nat.factorial_lt_of_lt hi hil
  have hq1 : 1 < l.factorial/i.factorial := by
    by_contra! h'
    have hm := Nat.mul_le_mul_right i.factorial h'
    rw [hq,one_mul] at hm
    omega
  have he : l.factorial/i.factorial=(l.factorial/i.factorial-1)+1 := by omega
  have h1 : p ∣ (1:ℕ) := by
    apply (Nat.dvd_add_iff_right hdiv).mpr
    rwa [←he]
  exact hp.not_dvd_one h1

private theorem odd_prime_product_bound (s : Finset ℕ) (i l x : ℕ)
    (hi : 1 ≤ i) (hil : i < l) (hx : x^2+i.factorial=l.factorial)
    (hs : ∀ p ∈ s, p.Prime ∧ padicValNat p i.factorial % 2 = 1) :
    ∏ p ∈ s, p ≤ l.factorial/i.factorial-1 := by
  have hq := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hil.le)
  have hlt := Nat.factorial_lt_of_lt hi hil
  have hq1 : 1 < l.factorial/i.factorial := by
    by_contra! h
    have hm := Nat.mul_le_mul_right i.factorial h
    rw [hq,one_mul] at hm
    omega
  have hdiv : (∏ p ∈ s, (p:ℤ)) ∣ ((l.factorial/i.factorial-1:ℕ):ℤ) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hne).isCoprime
    · intro p hp
      exact_mod_cast odd_prime_dvd_ratio_sub_one i l x p (hs p hp).1 hi hil hx (hs p hp).2
  have hd : (∏ p ∈ s, p) ∣ l.factorial/i.factorial-1 := by
    rw [← Nat.cast_prod] at hdiv
    exact_mod_cast hdiv
  exact Nat.le_of_dvd (by omega) hd

private theorem prime_once_value (p i : ℕ) (hp : p.Prime) (hpi : p ≤ i) (hip : i < 2*p) :
    padicValNat p i.factorial = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : i=p*1+(i-p) := by omega
  rw [he,padicValNat_factorial_mul_add 1 (by omega),padicValNat_factorial_mul]
  simp

-- Two adjacent factorial indices strictly below l cannot both appear in l!,
-- provided the smaller index is at least three. Bertrand supplies p in
-- (i/2,i); the zero-root valuation condition forces 2p>l, and the two
-- quotient-minus-one congruences then force p|i, impossible.
private theorem zero_root_no_adjacent (i l x y : ℕ) (hi : 3 ≤ i) (hil : i+1 < l)
    (hx : x^2+i.factorial=l.factorial) (hy : y^2+(i+1).factorial=l.factorial) : False := by
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (i/2) (by omega)
  have hpi : p < i := by
    by_contra! h
    have he : p=i := by omega
    have hEven : i%2=0 := by omega
    have h2 : 2 ∣ p := by omega
    have h := (Nat.dvd_prime hp).mp h2
    omega
  have h2p : l < 2*p := by
    by_contra! h
    exact prime_avoids_roots p i l x 0 l.factorial hp (by omega) (by omega) h hx (by simp) (dvd_zero _)
  have ho : padicValNat p i.factorial % 2 = 1 := by rw [prime_once_value p i hp (by omega) (by omega)]
  have ho' : padicValNat p (i+1).factorial % 2 = 1 := by rw [prime_once_value p (i+1) hp (by omega) (by omega)]
  have hdiv := odd_prime_dvd_ratio_sub_one i l x p hp (by omega) (by omega) hx ho
  have hdiv' := odd_prime_dvd_ratio_sub_one (i+1) l y p hp (by omega) hil hy ho'
  let q := l.factorial/(i+1).factorial
  let r := l.factorial/i.factorial
  have hq : q*(i+1).factorial=l.factorial := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hil.le)
  have hr : r*i.factorial=l.factorial := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  rw [Nat.factorial_succ,←mul_assoc] at hq
  have he : r=q*(i+1) := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos i) (hr.trans hq.symm)
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.factorial_le hil.le) (Nat.factorial_pos _)
  have hr1 : 1 ≤ r := Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)
  change p ∣ r-1 at hdiv
  change p ∣ q-1 at hdiv'
  have hmul := dvd_mul_of_dvd_left hdiv' (i+1)
  have hsub : r-1=(q-1)*(i+1)+i := by
    rw [he,Nat.sub_mul,one_mul]
    have hle : i+1 ≤ q*(i+1) := by simpa using Nat.mul_le_mul_right (i+1) hq1
    omega
  rw [hsub] at hdiv
  have hp_i := (Nat.dvd_add_iff_right hmul).mpr hdiv
  obtain ⟨v,hv⟩ := hp_i
  have hv2 : 2 ≤ v := by
    by_contra! hh
    interval_cases v <;> simp_all
  have hbig := Nat.mul_le_mul_left p hv2
  rw [←hv] at hbig
  omega


-- A second gap obeys a congruence modulo the *second*, not the first,
-- factorial. This uses the exact first gap rather than only local roots.
private theorem second_gap_congruence (A B C d e y z : ℕ)
    (_hAB : A < B) (hBC : B ∣ C) (_hd : 0 < d) (he : 0 < e)
    (hyz : y = z+e) (hxy : (y+d)^2+A=y^2+B)
    (hy : y^2+B=z^2+C) : B ∣ e*(A+d^2+d*e) := by
  have h1 : A+d^2+2*d*y=B := by nlinarith only [hxy]
  have h2 : B+e*(2*y-e)=C := by
    have h : e ≤ y := by omega
    have hs : 2*y=e+(2*y-e) := by omega
    nlinarith only [hy,hyz,congrArg (fun t : ℕ => e*t) hs]
  have h3 : e*B+d*B=e*(A+d^2+d*e)+d*C := by
    have hh := congrArg (fun t : ℕ => e*t) h1
    have hh' := congrArg (fun t : ℕ => d*t) h2
    have hs : 2*y=e+(2*y-e) := by omega
    have hm := congrArg (fun t : ℕ => d*e*t) hs
    nlinarith only [hh,hh',hm]
  have hL : B ∣ e*B+d*B := dvd_add (dvd_mul_left B e) (dvd_mul_left B d)
  have hR : B ∣ d*C := dvd_mul_of_dvd_right hBC _
  exact (Nat.dvd_add_iff_left hR).mpr (h3 ▸ hL)

private theorem second_gap_lower (A B C d e y z : ℕ)
    (hAB : A < B) (hBC : B ∣ C) (hd : 0 < d) (he : 0 < e)
    (hyz : y = z+e) (hxy : (y+d)^2+A=y^2+B)
    (hy : y^2+B=z^2+C) : B ≤ e*(A+d^2+d*e) := by
  exact Nat.le_of_dvd (by positivity) (second_gap_congruence A B C d e y z hAB hBC hd he hyz hxy hy)

-- Bracket the next integer gap between two consecutive integers.
private theorem integer_gap_between (A B d e y j L : ℤ)
    (hAB : A < B) (hd : 0 < d) (he : 0 < e) (hey : e ≤ y)
    (h1 : B = A+d^2+2*d*y) (h2 : e*(2*y-e)=j*B)
    (hL : L*(B-A) ≤ j*d*B)
    (hU : (L+1)*(B-A-d^2-d*(L+1)) > j*d*B) : False := by
  have heq : e*(B-A-d^2-d*e)=j*d*B := by
    calc
      e*(B-A-d^2-d*e) = d*(e*(2*y-e)) := by rw [h1]; ring
      _ = j*d*B := by rw [h2]; ring
  have hp : 0 < e*d*(d+e) := by positivity
  have hlow : L < e := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (by omega : 0 ≤ B-A)
    nlinarith only [hh,hp,heq,hL]
  have hle : L+1 ≤ e := by omega
  have hm : 0 ≤ (e-(L+1))*(2*y-e-(L+1)) := mul_nonneg (by omega) (by omega)
  have hc : (L+1)*(2*y-(L+1)) ≤ e*(2*y-e) := by nlinarith only [hm]
  have hc' := mul_le_mul_of_nonneg_left hc hd.le
  have hU' : (L+1)*(B-A-d^2-d*(L+1)) = d*((L+1)*(2*y-(L+1))) := by rw [h1]; ring
  rw [hU'] at hU
  rw [h2] at hc'
  nlinarith only [hc',h2,hU]

private theorem factorial_dominates_poly (j : ℕ) (hj : 11 ≤ j) :
    4*j^5 < j.factorial := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [Nat.factorial_succ]
    have h : (2*(j+1))^5 ≤ (3*j)^5 := Nat.pow_le_pow_left (by omega) 5
    simp only [mul_pow] at h
    norm_num at h
    have h' : (j+1)^5 ≤ 8*j^5 := by omega
    calc
      4*(j+1)^5 ≤ 4*(8*j^5) := Nat.mul_le_mul_left _ h'
      _ ≤ (j+1)*(4*j^5) := by
        calc
          4*(8*j^5) = 8*(4*j^5) := by ring
          _ ≤ (j+1)*(4*j^5) := Nat.mul_le_mul_right _ (by omega)
      _ < (j+1)*j.factorial := Nat.mul_lt_mul_of_pos_left ih (by omega)

private theorem next_index_small_gap (i j x y z N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hj : 11 ≤ j)
    (hd : 4*(x-y) ≤ j)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+(j+1).factorial=N) : False := by
  have hAB := Nat.factorial_lt_of_lt hi hij
  have hxy : y < x := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    omega
  have hBC : j.factorial < (j+1).factorial := Nat.factorial_lt_of_lt (by omega : 1 ≤ j) (Nat.lt_succ_self j)
  have hyz : z < y := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    omega
  have hpoly := factorial_dominates_poly j hj
  have hfac : j.factorial = j*(j-1).factorial := by
    conv_lhs => rw [show j = (j-1)+1 by omega, Nat.factorial_succ]
    congr 1; omega
  have hfac2 : j.factorial = j*(j-1)*(j-2).factorial := by
    rw [hfac]
    have hh : (j-1).factorial = (j-1)*(j-2).factorial := by
      conv_lhs => rw [show j-1 = (j-2)+1 by omega, Nat.factorial_succ]
      congr 1; omega
    rw [hh]
    ring
  have hcases : i = j-1 ∨ i ≤ j-2 := by omega
  rw [Nat.factorial_succ] at hz
  let d : ℤ := (x:ℤ)-y
  let e : ℤ := (y:ℤ)-z
  let A : ℤ := i.factorial
  let B : ℤ := j.factorial
  let J : ℤ := j
  have hJ : 11 ≤ J := by dsimp [J]; exact_mod_cast hj
  have hdpos : 0 < d := by dsimp [d]; omega
  have hepos : 0 < e := by dsimp [e]; omega
  have hey : e ≤ (y:ℤ) := by dsimp [e]; omega
  have hds : 4*d ≤ J := by dsimp [d,J]; omega
  have hdb : d ≤ J := by omega
  have hJ2 : J ≤ J^2 := by nlinarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hAB' : A < B := by dsimp [A,B]; exact_mod_cast hAB
  have hpoly' : 4*J^5 < B := by dsimp [J,B]; exact_mod_cast hpoly
  have h1 : B = A+d^2+2*d*y := by
    zify at hx hy
    dsimp [A,B,d]
    nlinarith only [hx,hy]
  have h2 : e*(2*(y:ℤ)-e)=J*B := by
    zify at hy hz
    dsimp [e,J,B]
    nlinarith only [hy,hz]
  have cost (U : ℤ) (hu : 0 ≤ U) (hu' : U ≤ J^2) :
      2*(U*d*(d+U)) < B := by
    have hh : d+U ≤ 2*J^2 := by omega
    have hprod : U*d*(d+U) ≤ J^2*J*(2*J^2) := by
      gcongr
    nlinarith only [hprod,hpoly']
  rcases hcases with hi' | hi'
  · have hBA : B = J*A := by
      dsimp [B,J,A]
      rw [hi']
      exact_mod_cast hfac
    let L := (J+1)*d
    let U := L+1
    have hUpos : 0 ≤ U := by dsimp [U,L]; positivity
    have hUbound : U ≤ J^2 := by
      dsimp [U,L]
      have h := mul_le_mul_of_nonneg_left hds (by omega : 0 ≤ J+1)
      nlinarith only [h,hJ,show 0 ≤ J^2 by positivity]
    have hcost := cost U hUpos hUbound
    have hL : L*(B-A) ≤ J*d*B := by
      dsimp [L]
      rw [hBA]
      have hh : 0 ≤ d*A := by positivity
      nlinarith only [hh]
    have hmargin : J ≤ 2*(J-d-1) := by omega
    have hm := mul_le_mul_of_nonneg_right hmargin hB.le
    have hc := mul_lt_mul_of_pos_left hcost (by omega : 0 < J)
    have hUpper : U*(B-A-d^2-d*U) > J*d*B := by
      have hh : J*(U*(B-A-d^2-d*U)-J*d*B) =
          (J-d-1)*B-J*(U*d*(d+U)) := by
        dsimp [U,L]
        rw [hBA]
        ring
      have hpos : 0 < J*(U*(B-A-d^2-d*U)-J*d*B) := by
        rw [hh]
        nlinarith only [hm,hc]
      exact sub_pos.mp (pos_of_mul_pos_right hpos (by omega : 0 ≤ J))
    exact integer_gap_between A B d e y J L hAB' hdpos hepos hey h1 h2 hL hUpper
  · have hBA : J*(J-1)*A ≤ B := by
      have hf := Nat.factorial_le hi'
      have hmul := Nat.mul_le_mul_left (j*(j-1)) hf
      rw [← hfac2] at hmul
      dsimp [J,A,B]
      zify [show 1 ≤ j by omega] at hmul
      exact hmul
    let L := J*d
    let U := L+1
    have hUpos : 0 ≤ U := by dsimp [U,L]; positivity
    have hUbound : 2*U ≤ J*(J-1) := by
      dsimp [U,L]
      have hh := mul_le_mul_of_nonneg_left hds (by omega : 0 ≤ J)
      nlinarith only [hh,hJ,show 0 ≤ (J-4)*(J-4) from mul_self_nonneg _]
    have hUbound' : U ≤ J^2 := by nlinarith only [hUbound,hJ,hUpos]
    have hcost := cost U hUpos hUbound'
    have hm := mul_le_mul_of_nonneg_right hUbound hA.le
    have hL : L*(B-A) ≤ J*d*B := by
      dsimp [L]
      have hh : 0 ≤ J*d*A := by positivity
      nlinarith only [hh]
    have hUpper : U*(B-A-d^2-d*U) > J*d*B := by
      have hh : U*(B-A-d^2-d*U)-J*d*B = B-U*A-U*d*(d+U) := by
        dsimp [U,L]
        ring
      apply sub_pos.mp
      rw [hh]
      nlinarith only [hm,hBA,hcost]
    exact integer_gap_between A B d e y J L hAB' hdpos hepos hey h1 h2 hL hUpper

-- A necessary lower bound for the cost of rounding the linearized gap.
private theorem general_gap_cost (A B C d e y z q : ℕ)
    (_hAB : A < B) (hd : 0 < d) (he : 0 < e)
    (hyz : y=z+e) (hxy : (y+d)^2+A=y^2+B)
    (hy : y^2+B=z^2+C) (hq : C=(q+1)*B) :
    B ≤ (q*d+1)*(A+d^2+d*(q*d+1)) := by
  zify at hd he hyz hxy hy hq ⊢
  have h1 : (B:ℤ) = A+(d:ℤ)^2+2*d*y := by nlinarith only [hxy]
  have h2 : (e:ℤ)*(2*y-e) = q*B := by
    rw [hq] at hy
    nlinarith only [hy,hyz,congrArg (fun t : ℤ => t^2) hyz]
  have hh : (e:ℤ)*(B-A-d^2-d*e)=q*d*B := by
    calc
      (e:ℤ)*(B-A-d^2-d*e) = d*(e*(2*y-e)) := by rw [h1]; ring
      _ = q*d*B := by rw [h2]; ring
  have hpos : 0 < (e:ℤ)*(A+d^2+d*e) := by positivity
  have hlow : (q:ℤ)*d < e := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ (B:ℤ) by positivity)
    nlinarith only [hm,hh,hpos]
  have hU : (q:ℤ)*d+1 ≤ e := by omega
  have hmono : 0 ≤ ((e:ℤ)-(q*d+1))*(2*y-e-(q*d+1)) :=
    mul_nonneg (by omega) (by omega)
  have hmono' : ((q:ℤ)*d+1)*(2*y-(q*d+1)) ≤ e*(2*y-e) := by
    nlinarith only [hmono]
  have hc := mul_le_mul_of_nonneg_left hmono' (show 0 ≤ (d:ℤ) by positivity)
  rw [h2] at hc
  have hEq : ((q:ℤ)*d+1)*(B-A-d^2-d*(q*d+1)) = d*((q*d+1)*(2*y-(q*d+1))) := by
    rw [h1]; ring
  nlinarith only [hEq,hc]

private theorem factorial_gap_cost (i j k x y z N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) :
    let q := k.factorial / j.factorial - 1
    let d := x-y
    j.factorial ≤ (q*d+1)*(i.factorial+d^2+d*(q*d+1)) := by
  have hxy := ordered_roots hi hij hx hy
  have hyz := ordered_roots (by omega) hjk hy hz
  have hab := Nat.factorial_lt_of_lt hi hij
  have hbc := Nat.factorial_lt_of_lt (by omega : 1 ≤ j) hjk
  have hdiv := Nat.factorial_dvd_factorial hjk.le
  have heq := Nat.div_mul_cancel hdiv
  have hq : 1 ≤ k.factorial / j.factorial := Nat.div_pos hbc.le (Nat.factorial_pos j)
  have hq' : k.factorial = (k.factorial / j.factorial - 1 + 1)*j.factorial := by
    rw [show k.factorial / j.factorial - 1 + 1 = k.factorial / j.factorial by omega, heq]
  exact general_gap_cost _ _ _ (x-y) (y-z) y z _ hab (by omega) (by omega)
    (by omega) (by rw [show y+(x-y)=x by omega, hx, hy]) (hy.trans hz.symm) hq'

-- The first-pair size constraint and the next-gap rounding cost give a
-- restriction on how far apart the two later offsets can lie.
private theorem ratio_separation_bound (A B C D d q : ℕ)
    (hB : 0 < B) (hd : 0 < d) (hq : 0 < q)
    (hC : C = (q+1)*B)
    (hA : A ≤ q*d^2)
    (hcost : B ≤ (q*d+1)*(A+d^2+d*(q*d+1)))
    (hgap : 4*d^2*(D-B) ≤ B^2) : (D-B)^3 ≤ (C-B)^4 := by
  have hqd : 1 ≤ q*d := Nat.mul_pos hq hd
  have hU : q*d+1 ≤ 2*q*d := by
    rw [mul_assoc]; omega
  have hD : d^2 ≤ q*d^2 := by
    simpa using Nat.mul_le_mul_right (d^2) hq
  have hU' := Nat.mul_le_mul_left d hU
  have hs : A+d^2+d*(q*d+1) ≤ 4*q*d^2 := by
    have he : d*(2*q*d)=2*q*d^2 := by ring
    rw [he, mul_assoc] at hU'
    rw [mul_assoc]
    omega
  have hb : B ≤ 8*q^2*d^3 := by
    calc
      B ≤ (q*d+1)*(A+d^2+d*(q*d+1)) := hcost
      _ ≤ (2*q*d)*(4*q*d^2) := Nat.mul_le_mul hU hs
      _ = 8*q^2*d^3 := by ring
  have hb2 : B^2 ≤ 64*q^4*d^6 := by
    calc
      B^2 ≤ (8*q^2*d^3)^2 := Nat.pow_le_pow_left hb 2
      _ = 64*q^4*d^6 := by ring
  have hg3 : 64*d^6*(D-B)^3 ≤ B^6 := by
    calc
      64*d^6*(D-B)^3 = (4*d^2*(D-B))^3 := by ring
      _ ≤ (B^2)^3 := Nat.pow_le_pow_left hgap 3
      _ = B^6 := by ring
  have hcomb : B^2*(D-B)^3 ≤ B^2*(q*B)^4 := by
    calc
      B^2*(D-B)^3 ≤ (64*q^4*d^6)*(D-B)^3 := Nat.mul_le_mul_right _ hb2
      _ = q^4*(64*d^6*(D-B)^3) := by ring
      _ ≤ q^4*B^6 := Nat.mul_le_mul_left _ hg3
      _ = B^2*(q*B)^4 := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (by positivity : 0 < B^2)
  have he : C-B=q*B := by rw [hC,add_mul,one_mul,Nat.add_sub_cancel]
  simpa only [he] using hcancel


-- A late factorial limits the first positive gap by its required root size.
private theorem final_gap_square_bound (A B D x y w N : ℕ)
    (hxy : y < x) (hx : x^2+A=N) (hy : y^2+B=N) (hw : w^2+D=N) :
    4*(x-y)^2*(D-B) ≤ B^2 := by
  let d := x-y
  have he : x = y+d := by dsimp [d]; omega
  have hd : 2*d*y ≤ B := by
    rw [he] at hx
    nlinarith only [hx,hy,show 0 ≤ d^2 by positivity]
  have hD : D-B ≤ y^2 := by omega
  change 4*d^2*(D-B) ≤ B^2
  calc
    4*d^2*(D-B) ≤ 4*d^2*y^2 := Nat.mul_le_mul_left _ hD
    _ = (2*d*y)^2 := by ring
    _ ≤ B^2 := Nat.pow_le_pow_left hd 2


-- If the earliest factorial is relatively small, the late factorials
-- cannot be separated by an arbitrarily large multiplicative ratio.
private theorem factorial_ratio_separation (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N)
    (hA : i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2) :
    (l.factorial-j.factorial)^3 ≤ (k.factorial-j.factorial)^4 := by
  have hxy := ordered_roots hi hij hx hy
  have hbc := Nat.factorial_lt_of_lt (by omega : 1 ≤ j) hjk
  have hdiv := Nat.factorial_dvd_factorial hjk.le
  have heq := Nat.div_mul_cancel hdiv
  have hq : 1 ≤ k.factorial / j.factorial := Nat.div_pos hbc.le (Nat.factorial_pos j)
  have hq' : k.factorial = (k.factorial / j.factorial - 1 + 1)*j.factorial := by
    rw [show k.factorial / j.factorial - 1 + 1 = k.factorial / j.factorial by omega, heq]
  have hqp : 0 < k.factorial / j.factorial - 1 := by
    by_contra! h
    have hzero : k.factorial / j.factorial - 1 = 0 := Nat.eq_zero_of_le_zero h
    rw [hzero,zero_add,one_mul] at hq'
    omega
  exact ratio_separation_bound i.factorial j.factorial k.factorial l.factorial (x-y)
    (k.factorial/j.factorial-1) (Nat.factorial_pos j) (by omega) hqp hq' hA
    (factorial_gap_cost i j k x y z N hi hij hjk hx hy hz)
    (final_gap_square_bound _ _ _ _ _ _ _ hxy hx hy hw)


-- If the gaps lie on a common lattice, the Vandermonde divisibility can
-- be strengthened by removing powers of the lattice step.
private theorem normalized_three_gap_dvd (B h a b z : ℕ)
    (ha : B ∣ (z+h*a)^2-z^2)
    (hb : B ∣ z^2-(z-h*b)^2) (hz : h*b ≤ z) :
    B ∣ Nat.gcd h (2*z) * (h*a*b*(a+b)) := by
  have hy : (z+h*a)^2-z^2 = 2*z*h*a+h^2*a^2 := by
    have he : z^2 ≤ (z+h*a)^2 := Nat.pow_le_pow_left (by omega) 2
    zify [he]
    ring
  have hw : z^2-(z-h*b)^2 = 2*z*h*b-h^2*b^2 := by
    have he : (z-h*b)^2 ≤ z^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
    have he' : h^2*b^2 ≤ 2*z*h*b := by
      calc
        h^2*b^2 = (h*b)*(h*b) := by ring
        _ ≤ (2*z)*(h*b) := Nat.mul_le_mul_right _ (by omega)
        _ = 2*z*h*b := by ring
    zify [hz,he,he']
    ring
  have hlin : b*((z+h*a)^2-z^2) = a*(z^2-(z-h*b)^2)+h*(h*a*b*(a+b)) := by
    rw [hy,hw]
    have he : h^2*b^2 ≤ 2*z*h*b := by
      calc
        h^2*b^2 = (h*b)*(h*b) := by ring
        _ ≤ (2*z)*(h*b) := Nat.mul_le_mul_right _ (by omega)
        _ = 2*z*h*b := by ring
    zify [he]
    ring
  have hh : B ∣ h*(h*a*b*(a+b)) := by
    have hL : B ∣ b*((z+h*a)^2-z^2) := dvd_mul_of_dvd_right ha _
    rw [hlin] at hL
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hb a)).mpr hL
  have hlin' : b*(a+b)*((z+h*a)^2-z^2) = 2*z*(h*a*b*(a+b))+a*(h*(h*a*b*(a+b))) := by
    rw [hy]
    ring
  have hz' : B ∣ 2*z*(h*a*b*(a+b)) := by
    have hL : B ∣ b*(a+b)*((z+h*a)^2-z^2) := dvd_mul_of_dvd_right ha _
    rw [hlin'] at hL
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hh a)).mpr hL
  have hg := Nat.dvd_gcd hh hz'
  rwa [Nat.gcd_mul_right] at hg


-- Quantitative version: the common lattice step gives a stronger bound on
-- the final three offsets, retaining their exact differences.
private theorem normalized_three_gap_size (B C D y z w N : ℕ)
    (hyz : z < y) (hzw : w < z)
    (hBC : B ∣ C) (hBD : B ∣ D)
    (hy : y^2+B=N) (hz : z^2+C=N) (hw : w^2+D=N) :
    let h := Nat.gcd (y-z) (z-w)
    B*h^2*(z+w)^3 ≤ Nat.gcd h (2*z)*(C-B)*(D-C)*(D-B) := by
  let e := y-z
  let f := z-w
  let h := Nat.gcd e f
  let a := e/h
  let b := f/h
  have he : 0 < e := by dsimp [e]; omega
  have hf : 0 < f := by dsimp [f]; omega
  have hp : 0 < h := Nat.gcd_pos_of_pos_left _ he
  have hea : h*a = e := by
    dsimp [a]
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left e f)]
  have hfb : h*b = f := by
    dsimp [b]
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right e f)]
  have ha : 0 < a := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hea
    omega
  have hb : 0 < b := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hfb
    omega
  have hye : z+h*a=y := by rw [hea]; dsimp [e]; omega
  have hwf : z-h*b=w := by rw [hfb]; dsimp [f]; omega
  have hC : y^2-z^2=C-B := by omega
  have hD : z^2-w^2=D-C := by omega
  have hE : y^2-w^2=D-B := by omega
  have hdiv := normalized_three_gap_dvd B h a b z
    (by rw [hye,hC]; exact Nat.dvd_sub hBC (dvd_refl B))
    (by rw [hwf,hD]; exact Nat.dvd_sub hBD hBC)
    (by rw [hfb]; dsimp [f]; omega)
  have hg : 0 < Nat.gcd h (2*z) := Nat.gcd_pos_of_pos_left _ hp
  have hle := Nat.le_of_dvd (by positivity : 0 < Nat.gcd h (2*z)*(h*a*b*(a+b))) hdiv
  have hmul := Nat.mul_le_mul_right (h^2) hle
  have hprod : B*h^2 ≤ Nat.gcd h (2*z)*e*f*(e+f) := by
    calc
      B*h^2 ≤ Nat.gcd h (2*z)*(h*a*b*(a+b))*h^2 := hmul
      _ = Nat.gcd h (2*z)*(h*a)*(h*b)*(h*a+h*b) := by ring
      _ = Nat.gcd h (2*z)*e*f*(e+f) := by rw [hea,hfb]
  have h1 : e*(z+w) ≤ C-B := by
    have hh : e*(y+z)=C-B := by
      rw [← hC]; dsimp [e]
      zify [hyz.le, Nat.pow_le_pow_left hyz.le 2]
      ring
    calc
      e*(z+w) ≤ e*(y+z) := Nat.mul_le_mul_left _ (by omega)
      _ = C-B := hh
  have h2 : f*(z+w) = D-C := by
    rw [← hD]; dsimp [f]
    zify [hzw.le,Nat.pow_le_pow_left hzw.le 2]
    ring
  have h3 : (e+f)*(z+w) ≤ D-B := by
    have hh : e+f=y-w := by dsimp [e,f]; omega
    have hh' : (y-w)*(y+w)=D-B := by
      rw [← hE]
      have hwy : w ≤ y := by omega
      zify [hwy,Nat.pow_le_pow_left hwy 2]
      ring
    calc
      (e+f)*(z+w) ≤ (e+f)*(y+w) := Nat.mul_le_mul_left _ (by omega)
      _ = D-B := by rw [hh,hh']
  change B*h^2*(z+w)^3 ≤ Nat.gcd h (2*z)*(C-B)*(D-C)*(D-B)
  calc
    B*h^2*(z+w)^3 ≤ (Nat.gcd h (2*z)*e*f*(e+f))*(z+w)^3 := Nat.mul_le_mul_right _ hprod
    _ = Nat.gcd h (2*z)*(e*(z+w))*(f*(z+w))*((e+f)*(z+w)) := by ring
    _ ≤ Nat.gcd h (2*z)*(C-B)*(D-C)*(D-B) := by gcongr; exact h2.le



-- Three determinant expansions with different monomial columns give a
-- gcd-sensitive factor, instead of only the ordinary Vandermonde bound.
private theorem normalized_four_gap_dvd (A B h a b c w : ℕ)
    (hab : b ≤ a) (hbc : c ≤ b) (hAB : A ∣ B)
    (ha : A ∣ h*a*(2*w+h*a))
    (hb : B ∣ h*b*(2*w+h*b))
    (hc : B ∣ h*c*(2*w+h*c)) :
    A*B ∣ h^2*(Nat.gcd h (2*w))^2*(a*b*c*(a-b)*(a-c)*(b-c)) := by
  let P := a*b*c*(a-b)*(a-c)*(b-c)
  let U := h*a*(2*w+h*a)
  let V := h*b*(2*w+h*b)
  let W := h*c*(2*w+h*c)
  have huv : A*B ∣ U*V := mul_dvd_mul ha hb
  have huw : A*B ∣ U*W := mul_dvd_mul ha hc
  have hvw : A*B ∣ V*W := mul_dvd_mul (hAB.trans hb) hc
  have hdiv (r : ℕ) : A*B ∣ c^r*(U*V)*(a-b)+a^r*(V*W)*(b-c) := by
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hvw _) _)
  have hmid (r : ℕ) : A*B ∣ b^r*(U*W)*(a-c) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huw _) _
  have hac := hbc.trans hab
  have h1 : h^4*P + b^1*(U*W)*(a-c) = c^1*(U*V)*(a-b)+a^1*(V*W)*(b-c) := by
    dsimp [P,U,V,W]
    zify [hab,hbc,hac]
    ring
  have h2 : (2*w)*h^3*P + (c^2*(U*V)*(a-b)+a^2*(V*W)*(b-c)) = b^2*(U*W)*(a-c) := by
    dsimp [P,U,V,W]
    zify [hab,hbc,hac]
    ring
  have h3 : (2*w)^2*h^2*P + b^3*(U*W)*(a-c) = c^3*(U*V)*(a-b)+a^3*(V*W)*(b-c) := by
    dsimp [P,U,V,W]
    zify [hab,hbc,hac]
    ring
  have hd1 : A*B ∣ h^4*P := (Nat.dvd_add_iff_left (hmid 1)).mpr (h1.symm ▸ hdiv 1)
  have hd2 : A*B ∣ (2*w)*h^3*P := (Nat.dvd_add_iff_left (hdiv 2)).mpr (h2.symm ▸ hmid 2)
  have hd3 : A*B ∣ (2*w)^2*h^2*P := (Nat.dvd_add_iff_left (hmid 3)).mpr (h3.symm ▸ hdiv 3)
  let Q := h^2*P
  have hd1' : A*B ∣ h^2*Q := by convert hd1 using 1; dsimp [Q]; ring
  have hd2' : A*B ∣ (h*(2*w))*Q := by convert hd2 using 1; dsimp [Q]; ring
  have hd3' : A*B ∣ (2*w)^2*Q := by convert hd3 using 1; dsimp [Q]; ring
  have hg1 := Nat.dvd_gcd hd1' hd2'
  have hg2 := Nat.dvd_gcd hd2' hd3'
  rw [Nat.gcd_mul_right] at hg1 hg2
  have hg1' : A*B ∣ h*(Nat.gcd h (2*w))*Q := by
    simpa [pow_two, Nat.gcd_mul_left] using hg1
  have hg2' : A*B ∣ (2*w)*(Nat.gcd h (2*w))*Q := by
    have he : Nat.gcd (h*(2*w)) ((2*w)^2) = (2*w)*Nat.gcd h (2*w) := by
      rw [pow_two,Nat.gcd_mul_right,mul_comm]
    rwa [he] at hg2
  have hh := Nat.dvd_gcd hg1' hg2'
  rw [Nat.gcd_mul_right,Nat.gcd_mul_right] at hh
  change A*B ∣ h^2*(Nat.gcd h (2*w))^2*P
  convert hh using 1; dsimp [Q]; ring


private theorem natural_square_gap (x y : ℕ) (hy : y ≤ x) :
    (x-y)*(x+y)=x^2-y^2 := by
  zify [hy,Nat.pow_le_pow_left hy 2]
  ring

-- A common positive divisor h of the three differences from w yields a
-- gain of h^4 / gcd(h,2w)^2 in the four-root Vandermonde size inequality.
private theorem normalized_four_gap_size (A B C D x y z w N h : ℕ)
    (hxy : y < x) (hyz : z < y) (hzw : w < z)
    (hh : 0 < h) (hdx : h ∣ x-w) (hdy : h ∣ y-w) (hdz : h ∣ z-w)
    (hAB : A ∣ B) (hBC : B ∣ C) (hBD : B ∣ D)
    (hx : x^2+A=N) (hy : y^2+B=N) (hz : z^2+C=N) (hw : w^2+D=N) :
    A*B*h^4*(z+w)^6 ≤ (Nat.gcd h (2*w))^2*(B-A)*(C-A)*(D-A)*(C-B)*(D-B)*(D-C) := by
  let a := (x-w)/h
  let b := (y-w)/h
  let c := (z-w)/h
  have ha : h*a=x-w := by dsimp [a]; rw [mul_comm,Nat.div_mul_cancel hdx]
  have hb : h*b=y-w := by dsimp [b]; rw [mul_comm,Nat.div_mul_cancel hdy]
  have hc : h*c=z-w := by dsimp [c]; rw [mul_comm,Nat.div_mul_cancel hdz]
  have hab : b < a := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left h hn
    rw [ha,hb] at hm
    omega
  have hbc : c < b := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left h hn
    rw [hb,hc] at hm
    omega
  have hcp : 0 < c := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hc
    omega
  have hap : 0 < a := by omega
  have hbp : 0 < b := by omega
  have hab' : h*(a-b)=x-y := by rw [Nat.mul_sub_left_distrib,ha,hb]; omega
  have hac' : h*(a-c)=x-z := by rw [Nat.mul_sub_left_distrib,ha,hc]; omega
  have hbc' : h*(b-c)=y-z := by rw [Nat.mul_sub_left_distrib,hb,hc]; omega
  have hu : h*a*(2*w+h*a)=D-A := by
    calc
      h*a*(2*w+h*a)=(x-w)*(x+w) := by rw [ha]; congr 1; omega
      _ = x^2-w^2 := natural_square_gap x w (by omega)
      _ = D-A := by omega
  have hv : h*b*(2*w+h*b)=D-B := by
    calc
      h*b*(2*w+h*b)=(y-w)*(y+w) := by rw [hb]; congr 1; omega
      _ = y^2-w^2 := natural_square_gap y w (by omega)
      _ = D-B := by omega
  have hv' : h*c*(2*w+h*c)=D-C := by
    calc
      h*c*(2*w+h*c)=(z-w)*(z+w) := by rw [hc]; congr 1; omega
      _ = z^2-w^2 := natural_square_gap z w (by omega)
      _ = D-C := by omega
  have hdiv := normalized_four_gap_dvd A B h a b c w hab.le hbc.le hAB
    (by rw [hu]; exact Nat.dvd_sub (hAB.trans hBD) (dvd_refl A))
    (by rw [hv]; exact Nat.dvd_sub hBD (dvd_refl B))
    (by rw [hv']; exact Nat.dvd_sub hBD hBC)
  have hg : 0 < Nat.gcd h (2*w) := Nat.gcd_pos_of_pos_left _ hh
  have hpab : 0 < a-b := by omega
  have hpac : 0 < a-c := by omega
  have hpbc : 0 < b-c := by omega
  have hle := Nat.le_of_dvd (by positivity : 0 < h^2*(Nat.gcd h (2*w))^2*(a*b*c*(a-b)*(a-c)*(b-c))) hdiv
  have hprod : A*B*h^4 ≤ (Nat.gcd h (2*w))^2*(x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w) := by
    calc
      A*B*h^4 ≤ (h^2*(Nat.gcd h (2*w))^2*(a*b*c*(a-b)*(a-c)*(b-c)))*h^4 := Nat.mul_le_mul_right _ hle
      _ = (Nat.gcd h (2*w))^2*(h*(a-b))*(h*(a-c))*(h*a)*(h*(b-c))*(h*b)*(h*c) := by ring
      _ = _ := by rw [hab',hac',ha,hbc',hb,hc]
  let T := z+w
  have gap (u v fu fv : ℕ) (hvu : v ≤ u) (ht : T ≤ u+v)
      (he : u^2+fu=v^2+fv) : (u-v)*T ≤ fv-fu := by
    calc
      (u-v)*T ≤ (u-v)*(u+v) := Nat.mul_le_mul_left _ ht
      _ = u^2-v^2 := natural_square_gap u v hvu
      _ = fv-fu := by omega
  have h1 := gap x y A B hxy.le (by dsimp [T]; omega) (hx.trans hy.symm)
  have h2 := gap x z A C (by omega) (by dsimp [T]; omega) (hx.trans hz.symm)
  have h3 := gap x w A D (by omega) (by dsimp [T]; omega) (hx.trans hw.symm)
  have h4 := gap y z B C hyz.le (by dsimp [T]; omega) (hy.trans hz.symm)
  have h5 := gap y w B D (by omega) (by dsimp [T]; omega) (hy.trans hw.symm)
  have h6 := gap z w C D hzw.le (by dsimp [T]; omega) (hz.trans hw.symm)
  change A*B*h^4*T^6 ≤ (Nat.gcd h (2*w))^2*(B-A)*(C-A)*(D-A)*(C-B)*(D-B)*(D-C)
  calc
    A*B*h^4*T^6 ≤ ((Nat.gcd h (2*w))^2*(x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w))*T^6 := Nat.mul_le_mul_right _ hprod
    _ = (Nat.gcd h (2*w))^2*((x-y)*T)*((x-z)*T)*((x-w)*T)*((y-z)*T)*((y-w)*T)*((z-w)*T) := by ring
    _ ≤ _ := by gcongr


private theorem factorial_normalized_gaps (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N) :
    (let h := Nat.gcd (y-z) (z-w)
     j.factorial*h^2*(z+w)^3 ≤ Nat.gcd h (2*z)*(k.factorial-j.factorial)*(l.factorial-k.factorial)*(l.factorial-j.factorial)) ∧
    (let h := Nat.gcd (x-w) (Nat.gcd (y-w) (z-w))
     i.factorial*j.factorial*h^4*(z+w)^6 ≤ (Nat.gcd h (2*w))^2*
       (j.factorial-i.factorial)*(k.factorial-i.factorial)*(l.factorial-i.factorial)*
       (k.factorial-j.factorial)*(l.factorial-j.factorial)*(l.factorial-k.factorial)) := by
  have hxy := ordered_roots hi hij hx hy
  have hyz := ordered_roots (by omega) hjk hy hz
  have hzw := ordered_roots (by omega) hkl hz hw
  have hAB := Nat.factorial_dvd_factorial hij.le
  have hBC := Nat.factorial_dvd_factorial hjk.le
  have hBD := Nat.factorial_dvd_factorial (hjk.trans hkl).le
  refine ⟨normalized_three_gap_size _ _ _ _ _ _ _ hyz hzw hBC hBD hy hz hw, ?_⟩
  let h := Nat.gcd (x-w) (Nat.gcd (y-w) (z-w))
  have hp : 0 < h := Nat.gcd_pos_of_pos_left _ (by omega)
  exact normalized_four_gap_size _ _ _ _ _ _ _ _ _ h hxy hyz hzw hp
    (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)) hAB hBC hBD hx hy hz hw

-- A common value carrying an odd factorial valuation forces all later
-- factorial ratios to be 1 modulo the corresponding prime.
private theorem odd_common_ratio (A B N x y p r : ℕ) (hp : p.Prime)
    (hA : 0 < A) (hAB : A ∣ B) (hABlt : A < B)
    (ha : p^(2*r+1) ∣ A) (ha' : ¬ p^(2*r+2) ∣ A)
    (hN : p^(2*r+1) ∣ N)
    (hx : x^2+A=N) (hy : y^2+B=N) : p ∣ B/A-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsquare (u : ℕ) (h : p^(2*r+1) ∣ u^2) : p^(2*r+2) ∣ u^2 := by
    by_cases h0 : u=0
    · simp [h0]
    have hv := (padicValNat_dvd_iff_le (p := p) (pow_ne_zero 2 h0)).mp h
    rw [padicValNat.pow] at hv
    apply (padicValNat_dvd_iff_le (p := p) (pow_ne_zero 2 h0)).mpr
    rw [padicValNat.pow]
    omega
  have hX : p^(2*r+2) ∣ x^2 := hsquare x ((Nat.dvd_add_iff_left ha).mpr (hx ▸ hN))
  have hb : p^(2*r+1) ∣ B := ha.trans hAB
  have hY : p^(2*r+2) ∣ y^2 := hsquare y ((Nat.dvd_add_iff_left hb).mpr (hy ▸ hN))
  have hdiff : p^(2*r+2) ∣ B-A := by
    have he : B-A=x^2-y^2 := by omega
    rw [he]
    exact Nat.dvd_sub hX hY
  have hq : (B/A)*A=B := Nat.div_mul_cancel hAB
  have hq1 : 1 < B/A := by
    by_contra! h
    have hh := Nat.mul_le_mul_right A h
    rw [hq,one_mul] at hh
    omega
  have he : B-A=A*(B/A-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,mul_comm A (B/A),hq]
  rw [he] at hdiff
  have ha0 : A ≠ 0 := by omega
  have hq0 : B/A-1 ≠ 0 := by omega
  have hv := (padicValNat_dvd_iff_le (p := p) (mul_ne_zero ha0 hq0)).mp hdiff
  rw [padicValNat.mul ha0 hq0] at hv
  have hva : padicValNat p A < 2*r+2 := by
    by_contra! h
    exact ha' ((padicValNat_dvd_iff_le (p := p) ha0).mpr h)
  have hd := (padicValNat_dvd_iff_le (p := p) hq0).mpr (show 1 ≤ padicValNat p (B/A-1) by omega)
  simpa using hd

private theorem factorial_odd_common_ratio (i j N x y p r : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hij : i < j)
    (ha : p^(2*r+1) ∣ i.factorial) (ha' : ¬ p^(2*r+2) ∣ i.factorial)
    (hN : p^(2*r+1) ∣ N)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N) : p ∣ j.factorial/i.factorial-1 :=
  odd_common_ratio _ _ _ _ _ _ _ hp (Nat.factorial_pos _) (Nat.factorial_dvd_factorial hij.le)
    (Nat.factorial_lt_of_lt hi hij) ha ha' hN hx hy

private theorem once_common_ratio (i j N x y p : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hij : i < j) (hpi : p ≤ i) (hip : i < 2*p)
    (hN : p ∣ N) (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N) : p ∣ j.factorial/i.factorial-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := prime_once_value p i hp hpi hip
  apply factorial_odd_common_ratio i j N x y p 0 hp hi hij
  · simpa using hp.dvd_factorial.mpr hpi
  · change ¬ p^2 ∣ i.factorial
    intro h
    have h' := (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero i)).mp h
    omega
  · simpa using hN
  · exact hx
  · exact hy

private theorem adjacent_prime_avoids_common_value (i N x y p : ℕ) (hp : p.Prime)
    (hpi : p < i) (hip : i < 2*p)
    (hx : x^2+i.factorial=N) (hy : y^2+(i+1).factorial=N) : ¬ p ∣ N := by
  intro hN
  have h := once_common_ratio i (i+1) N x y p hp (by omega) (by omega) hpi.le hip hN hx hy
  rw [Nat.factorial_succ,Nat.mul_div_cancel _ (Nat.factorial_pos _),Nat.add_sub_cancel] at h
  have h2 := Nat.le_of_dvd (by omega : 0 < i) h
  obtain ⟨t,ht⟩ := h
  have ht2 : 2 ≤ t := by
    by_contra! hn
    interval_cases t <;> simp_all
  have hbig := Nat.mul_le_mul_left p ht2
  rw [←ht] at hbig
  omega


private def risingProduct (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (i+m+1)*risingProduct i m

private theorem factorial_rising (i m : ℕ) : (i+m).factorial = risingProduct i m * i.factorial := by
  induction m with
  | zero => simp [risingProduct]
  | succ m ih =>
    rw [show i+(m+1)=i+m+1 by omega,Nat.factorial_succ,ih,risingProduct,mul_assoc]

private theorem factorial_ratio_rising (i m : ℕ) : (i+m).factorial/i.factorial = risingProduct i m := by
  rw [factorial_rising,Nat.mul_div_cancel _ (Nat.factorial_pos _)]

private theorem ratio_mul (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    (k.factorial/j.factorial)*(j.factorial/i.factorial) = k.factorial/i.factorial := by
  have h1 := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hij)
  have h2 := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hjk)
  have h3 := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (hij.trans hjk))
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos i)
  rw [mul_assoc,h1,h2,h3]

private theorem ratio_cast_one (i j p : ℕ) (hij : i ≤ j) (hp : p ∣ j.factorial/i.factorial-1) :
    ((j.factorial/i.factorial : ℕ): ZMod p)=1 := by
  have hpos : 1 ≤ j.factorial/i.factorial := Nat.div_pos (Nat.factorial_le hij) (Nat.factorial_pos _)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  rw [Nat.cast_sub hpos,Nat.cast_one,sub_eq_zero] at h
  exact h

private theorem three_ratio_cast_one (i j k N x y z p : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hpi : p ≤ i) (hip : i < 2*p)
    (hN : p ∣ N) (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N) (hz : z^2+k.factorial=N) :
    ((j.factorial/i.factorial : ℕ): ZMod p)=1 ∧ ((k.factorial/j.factorial : ℕ): ZMod p)=1 := by
  have h1 := ratio_cast_one i j p hij.le (once_common_ratio i j N x y p hp hi hij hpi hip hN hx hy)
  have h2 := ratio_cast_one i k p (hij.trans hjk).le (once_common_ratio i k N x z p hp hi (hij.trans hjk) hpi hip hN hx hz)
  have h3 := congrArg (fun t : ℕ => (t:ZMod p)) (ratio_mul i j k hij.le hjk.le)
  rw [Nat.cast_mul,h1,h2,mul_one] at h3
  exact ⟨h1,h3⟩

private theorem three_rising_cast_one (i m n N x y z p : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hm : 0 < m) (hn : 0 < n) (hpi : p ≤ i) (hip : i < 2*p)
    (hN : p ∣ N) (hx : x^2+i.factorial=N) (hy : y^2+(i+m).factorial=N) (hz : z^2+(i+m+n).factorial=N) :
    (risingProduct i m : ZMod p)=1 ∧ (risingProduct (i+m) n : ZMod p)=1 := by
  have h := three_ratio_cast_one i (i+m) (i+m+n) N x y z p hp hi (by omega) (by omega) hpi hip hN hx hy hz
  rw [factorial_ratio_rising,factorial_ratio_rising] at h
  exact h


private theorem gap_bezout_1_1 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1))=1) (hg : ((t + 2))=1) : (1:R)=0 := by
  calc
    (1:R) = ((-1) * t ^ 0)*(((t + 1))-1) + ((1) * t ^ 0)*(((t + 2))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_1_2 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1))=1) (hg : ((t + 2) * (t + 3))=1) : (5:R)=0 := by
  calc
    (5:R) = ((-5) * t ^ 0 + (-1) * t ^ 1)*(((t + 1))-1) + ((1) * t ^ 0)*(((t + 2) * (t + 3))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_1_3 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1))=1) (hg : ((t + 2) * (t + 3) * (t + 4))=1) : (23:R)=0 := by
  calc
    (23:R) = ((-26) * t ^ 0 + (-9) * t ^ 1 + (-1) * t ^ 2)*(((t + 1))-1) + ((1) * t ^ 0)*(((t + 2) * (t + 3) * (t + 4))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_1_4 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1))=1) (hg : ((t + 2) * (t + 3) * (t + 4) * (t + 5))=1) : (119:R)=0 := by
  calc
    (119:R) = ((-154) * t ^ 0 + (-71) * t ^ 1 + (-14) * t ^ 2 + (-1) * t ^ 3)*(((t + 1))-1) + ((1) * t ^ 0)*(((t + 2) * (t + 3) * (t + 4) * (t + 5))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_2_1 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2))=1) (hg : ((t + 3))=1) : (1:R)=0 := by
  calc
    (1:R) = ((-1) * t ^ 0)*(((t + 1) * (t + 2))-1) + ((1) * t ^ 0 + (1) * t ^ 1)*(((t + 3))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_2_2 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2))=1) (hg : ((t + 3) * (t + 4))=1) : (2:R)=0 := by
  calc
    (2:R) = ((-9) * t ^ 0 + (-2) * t ^ 1)*(((t + 1) * (t + 2))-1) + ((1) * t ^ 0 + (2) * t ^ 1)*(((t + 3) * (t + 4))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_2_3 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2))=1) (hg : ((t + 3) * (t + 4) * (t + 5))=1) : (11:R)=0 := by
  calc
    (11:R) = ((424) * t ^ 0 + (178) * t ^ 1 + (19) * t ^ 2)*(((t + 1) * (t + 2))-1) + ((-7) * t ^ 0 + (-19) * t ^ 1)*(((t + 3) * (t + 4) * (t + 5))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_2_4 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2))=1) (hg : ((t + 3) * (t + 4) * (t + 5) * (t + 6))=1) : (398:R)=0 := by
  calc
    (398:R) = ((7219) * t ^ 0 + (4227) * t ^ 1 + (829) * t ^ 2 + (54) * t ^ 3)*(((t + 1) * (t + 2))-1) + ((-19) * t ^ 0 + (-54) * t ^ 1)*(((t + 3) * (t + 4) * (t + 5) * (t + 6))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_3_1 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3))=1) (hg : ((t + 4))=1) : (1:R)=0 := by
  calc
    (1:R) = ((-1) * t ^ 0)*(((t + 1) * (t + 2) * (t + 3))-1) + ((2) * t ^ 0 + (3) * t ^ 1 + (1) * t ^ 2)*(((t + 4))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_3_2 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3))=1) (hg : ((t + 4) * (t + 5))=1) : (101:R)=0 := by
  calc
    (101:R) = ((-109) * t ^ 0 + (-19) * t ^ 1)*(((t + 1) * (t + 2) * (t + 3))-1) + ((34) * t ^ 0 + (52) * t ^ 1 + (19) * t ^ 2)*(((t + 4) * (t + 5))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_3_3 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3))=1) (hg : ((t + 4) * (t + 5) * (t + 6))=1) : (1041:R)=0 := by
  calc
    (1041:R) = ((-1672) * t ^ 0 + (-561) * t ^ 1 + (-48) * t ^ 2)*(((t + 1) * (t + 2) * (t + 3))-1) + ((79) * t ^ 0 + (129) * t ^ 1 + (48) * t ^ 2)*(((t + 4) * (t + 5) * (t + 6))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_3_4 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3))=1) (hg : ((t + 4) * (t + 5) * (t + 6) * (t + 7))=1) : (1259641:R)=0 := by
  calc
    (1259641:R) = ((-3425241) * t ^ 0 + (-1622162) * t ^ 1 + (-258727) * t ^ 2 + (-13801) * t ^ 3)*(((t + 1) * (t + 2) * (t + 3))-1) + ((21914) * t ^ 0 + (37911) * t ^ 1 + (13801) * t ^ 2)*(((t + 4) * (t + 5) * (t + 6) * (t + 7))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_4_1 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3) * (t + 4))=1) (hg : ((t + 5))=1) : (1:R)=0 := by
  calc
    (1:R) = ((-1) * t ^ 0)*(((t + 1) * (t + 2) * (t + 3) * (t + 4))-1) + ((6) * t ^ 0 + (11) * t ^ 1 + (6) * t ^ 2 + (1) * t ^ 3)*(((t + 5))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_4_2 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3) * (t + 4))=1) (hg : ((t + 5) * (t + 6))=1) : (398:R)=0 := by
  calc
    (398:R) = ((359) * t ^ 0 + (54) * t ^ 1)*(((t + 1) * (t + 2) * (t + 3) * (t + 4))-1) + ((-271) * t ^ 0 + (-559) * t ^ 1 + (-305) * t ^ 2 + (-54) * t ^ 3)*(((t + 5) * (t + 6))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_4_3 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3) * (t + 4))=1) (hg : ((t + 5) * (t + 6) * (t + 7))=1) : (730273:R)=0 := by
  calc
    (730273:R) = ((696998) * t ^ 0 + (204459) * t ^ 1 + (15145) * t ^ 2)*(((t + 1) * (t + 2) * (t + 3) * (t + 4))-1) + ((-73209) * t ^ 0 + (-151766) * t ^ 1 + (-83299) * t ^ 2 + (-15145) * t ^ 3)*(((t + 5) * (t + 6) * (t + 7))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private theorem gap_bezout_4_4 (R : Type*) [CommRing R] (t : R)
    (hf : ((t + 1) * (t + 2) * (t + 3) * (t + 4))=1) (hg : ((t + 5) * (t + 6) * (t + 7) * (t + 8))=1) : (32752:R)=0 := by
  calc
    (32752:R) = ((55225) * t ^ 0 + (23093) * t ^ 1 + (3225) * t ^ 2 + (150) * t ^ 3)*(((t + 1) * (t + 2) * (t + 3) * (t + 4))-1) + ((-737) * t ^ 0 + (-1493) * t ^ 1 + (-825) * t ^ 2 + (-150) * t ^ 3)*(((t + 5) * (t + 6) * (t + 7) * (t + 8))-1) := by ring
    _ = 0 := by rw [hf,hg]; simp

private def gapCertificateConstant : ℕ := 151069081028031976081528083569280

private theorem small_gap_common_prime_dvd (i m n N x y z p : ℕ) (hp : p.Prime)
    (hi : 1 ≤ i) (hm : 1 ≤ m) (hm' : m ≤ 4) (hn : 1 ≤ n) (hn' : n ≤ 4)
    (hpi : p ≤ i) (hip : i < 2*p) (hN : p ∣ N)
    (hx : x^2+i.factorial=N) (hy : y^2+(i+m).factorial=N) (hz : z^2+(i+m+n).factorial=N) :
    p ∣ gapCertificateConstant := by
  obtain ⟨hf,hg⟩ := three_rising_cast_one i m n N x y z p hp hi (by omega) (by omega) hpi hip hN hx hy hz
  interval_cases m <;> interval_cases n

  · have hf' : (((i:ZMod p) + 1))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 2))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using gap_bezout_1_1 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 1 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 2) * ((i:ZMod p) + 3))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using gap_bezout_1_2 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 5 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 2) * ((i:ZMod p) + 3) * ((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 23 := (ZMod.natCast_eq_zero_iff 23 p).mp (by simpa using gap_bezout_1_3 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 23 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 2) * ((i:ZMod p) + 3) * ((i:ZMod p) + 4) * ((i:ZMod p) + 5))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 119 := (ZMod.natCast_eq_zero_iff 119 p).mp (by simpa using gap_bezout_1_4 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 119 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 3))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using gap_bezout_2_1 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 1 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 3) * ((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using gap_bezout_2_2 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 2 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 3) * ((i:ZMod p) + 4) * ((i:ZMod p) + 5))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using gap_bezout_2_3 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 11 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 3) * ((i:ZMod p) + 4) * ((i:ZMod p) + 5) * ((i:ZMod p) + 6))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 398 := (ZMod.natCast_eq_zero_iff 398 p).mp (by simpa using gap_bezout_2_4 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 398 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using gap_bezout_3_1 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 1 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 4) * ((i:ZMod p) + 5))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 101 := (ZMod.natCast_eq_zero_iff 101 p).mp (by simpa using gap_bezout_3_2 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 101 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 4) * ((i:ZMod p) + 5) * ((i:ZMod p) + 6))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 1041 := (ZMod.natCast_eq_zero_iff 1041 p).mp (by simpa using gap_bezout_3_3 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 1041 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 4) * ((i:ZMod p) + 5) * ((i:ZMod p) + 6) * ((i:ZMod p) + 7))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 1259641 := (ZMod.natCast_eq_zero_iff 1259641 p).mp (by simpa using gap_bezout_3_4 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 1259641 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3) * ((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 5))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using gap_bezout_4_1 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 1 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3) * ((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 5) * ((i:ZMod p) + 6))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 398 := (ZMod.natCast_eq_zero_iff 398 p).mp (by simpa using gap_bezout_4_2 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 398 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3) * ((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 5) * ((i:ZMod p) + 6) * ((i:ZMod p) + 7))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 730273 := (ZMod.natCast_eq_zero_iff 730273 p).mp (by simpa using gap_bezout_4_3 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 730273 ∣ gapCertificateConstant)

  · have hf' : (((i:ZMod p) + 1) * ((i:ZMod p) + 2) * ((i:ZMod p) + 3) * ((i:ZMod p) + 4))=1 := by
      norm_num [risingProduct] at hf
      linear_combination hf
    have hg' : (((i:ZMod p) + 5) * ((i:ZMod p) + 6) * ((i:ZMod p) + 7) * ((i:ZMod p) + 8))=1 := by
      norm_num [risingProduct] at hg
      linear_combination hg
    have h : p ∣ 32752 := (ZMod.natCast_eq_zero_iff 32752 p).mp (by simpa using gap_bezout_4_4 (ZMod p) (i:ZMod p) hf' hg')
    exact h.trans (by decide : 32752 ∣ gapCertificateConstant)

private theorem prime_dvd_prod_bound (p b : ℕ) (hp : p.Prime) (fs : List ℕ)
    (hd : p ∣ fs.prod) (hpos : ∀ q ∈ fs, 0<q) (hle : ∀ q ∈ fs, q≤b) : p≤b := by
  induction fs with
  | nil => exact False.elim (hp.not_dvd_one (by simpa using hd))
  | cons a fs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact (Nat.le_of_dvd (hpos a (by simp)) h).trans (hle a (by simp))
    · exact ih h (fun q hq => hpos q (by simp [hq])) (fun q hq => hle q (by simp [hq]))

private theorem gap_constant_prime_bound (p : ℕ) (hp : p.Prime) (hd : p ∣ gapCertificateConstant) : p ≤ 54767 := by
  apply prime_dvd_prod_bound p 54767 hp [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 23, 23, 23, 23, 89, 101, 199, 199, 347, 31751, 54767]
  · rw [show ([2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 17, 23, 23, 23, 23, 89, 101, 199, 199, 347, 31751, 54767] : List ℕ).prod = gapCertificateConstant by decide +kernel]; exact hd
  · simp
  · simp

private theorem prime_avoiding_gap_constant (i : ℕ) (hi : 15 ≤ i) :
    ∃ p : ℕ, p.Prime ∧ p ≤ i ∧ i < 2*p ∧ ¬ p ∣ gapCertificateConstant := by
  by_cases h : 109534 ≤ i
  · obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (i/2) (by omega)
    exact ⟨p,hp,by omega,by omega,fun hd => by have h' := gap_constant_prime_bound p hp hd; omega⟩

  by_cases h54773 : 54773 ≤ i
  · exact ⟨54773,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h27397 : 27397 ≤ i
  · exact ⟨27397,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h13709 : 13709 ≤ i
  · exact ⟨13709,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h6857 : 6857 ≤ i
  · exact ⟨6857,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h3433 : 3433 ≤ i
  · exact ⟨3433,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h1721 : 1721 ≤ i
  · exact ⟨1721,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h863 : 863 ≤ i
  · exact ⟨863,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h433 : 433 ≤ i
  · exact ⟨433,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h223 : 223 ≤ i
  · exact ⟨223,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h113 : 113 ≤ i
  · exact ⟨113,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h59 : 59 ≤ i
  · exact ⟨59,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h31 : 31 ≤ i
  · exact ⟨31,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h19 : 19 ≤ i
  · exact ⟨19,by norm_num,by omega,by omega,by decide +kernel⟩

  by_cases h13 : 13 ≤ i
  · exact ⟨13,by norm_num,by omega,by omega,by decide +kernel⟩

  omega

private theorem close_triple_prime_avoids_value (i m n N x y z : ℕ)
    (hi : 15 ≤ i) (hm : 1 ≤ m) (hm' : m ≤ 4) (hn : 1 ≤ n) (hn' : n ≤ 4)
    (hx : x^2+i.factorial=N) (hy : y^2+(i+m).factorial=N) (hz : z^2+(i+m+n).factorial=N) :
    ∃ p : ℕ, p.Prime ∧ p ≤ i ∧ i < 2*p ∧ ¬ p ∣ N := by
  obtain ⟨p,hp,hpi,hip,hno⟩ := prime_avoiding_gap_constant i hi
  exact ⟨p,hp,hpi,hip,fun hN => hno (small_gap_common_prime_dvd i m n N x y z p hp (by omega) hm hm' hn hn' hpi hip hN hx hy hz)⟩

private theorem zero_root_no_close_triple (i j k l x y z : ℕ)
    (hi : 15 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hm : j-i ≤ 4) (hn : k-j ≤ 4)
    (hx : x^2+i.factorial=l.factorial) (hy : y^2+j.factorial=l.factorial) (hz : z^2+k.factorial=l.factorial) : False := by
  have hj : i+(j-i)=j := by omega
  have hk : i+(j-i)+(k-j)=k := by omega
  obtain ⟨p,hp,hpi,hip,hno⟩ := close_triple_prime_avoids_value i (j-i) (k-j) l.factorial x y z hi
    (by omega) hm (by omega) hn hx (by rwa [hj]) (by rwa [hk])
  exact hno (hp.dvd_factorial.mpr (by omega))


-- If the common value is (t+2)!, the immediately preceding factorial
-- difference is (t+1)^2 * t!, which cannot be square for t≥2.
private theorem zero_root_no_penultimate (t z : ℕ) (ht : 2 ≤ t)
    (hz : z^2+(t+1).factorial=(t+2).factorial) : False := by
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (t/2) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hv := prime_once_value p t hp (by omega) (by omega)
  have h1 : (t+1).factorial=(t+1)*t.factorial := Nat.factorial_succ t
  have h2 : (t+2).factorial=(t+2)*(t+1)*t.factorial := by
    rw [show t+2=(t+1)+1 by omega,Nat.factorial_succ,h1]
    ring
  have hsq : z^2=(t+1)^2*t.factorial := by
    rw [h1,h2] at hz
    nlinarith only [hz]
  have hz0 : z ≠ 0 := by
    intro h
    have hpos : 0 < (t+1)^2*t.factorial := by positivity
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (Nat.ne_of_gt hpos) hsq.symm
  have hh := congrArg (padicValNat p) hsq
  rw [padicValNat.pow,padicValNat.mul (pow_ne_zero 2 (by omega)) (Nat.factorial_ne_zero t),padicValNat.pow,hv] at hh
  omega


private def vandermondeFour (x y z w : ℤ) := (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)
private def weightedDet (U V W r s t : ℤ) := U*W^2*s+V*U^2*t+W*V^2*r-U*V^2*t-V*W^2*r-W*U^2*s

-- The third column is arbitrary. Factoring the first two columns of the
-- determinant uses two copies of the smaller modulus and one of the larger.
private theorem weighted_det_dvd (A B U V W r s t : ℤ)
    (hAB : A ∣ B) (hU : A ∣ U) (hV : B ∣ V) (hW : B ∣ W) :
    A^2*B ∣ weightedDet U V W r s t := by
  obtain ⟨h,hh⟩ := hAB
  obtain ⟨u,hu⟩ := hU
  obtain ⟨v,hv⟩ := hV
  obtain ⟨b,hb⟩ := hW
  refine ⟨h*u*b^2*s+v*u^2*t+h^2*b*v^2*r-h*u*v^2*t-h^2*v*b^2*r-b*u^2*s,?_⟩
  unfold weightedDet
  rw [hu,hv,hb,hh]
  ring

private theorem higher_vandermonde_dvd (A B x y z w : ℤ)
    (hAB : A ∣ B) (hx : A ∣ x^2-w^2) (hy : B ∣ y^2-w^2) (hz : B ∣ z^2-w^2) :
    (A^2*B ∣ vandermondeFour x y z w * (x+y+z+w)) ∧
    (A^2*B ∣ vandermondeFour x y z w * (x*y*z+x*y*w+x*z*w+y*z*w)) ∧
    (A^2*B ∣ vandermondeFour x y z w * (x*y+x*z+x*w+y*z+y*w+z*w+2*w^2)) := by
  let U := x^2-w^2
  let V := y^2-w^2
  let W := z^2-w^2
  have h1 := weighted_det_dvd A B U V W (x-w) (y-w) (z-w) hAB hx hy hz
  have h2 := weighted_det_dvd A B U V W (w^3-x^3) (w^3-y^3) (w^3-z^3) hAB hx hy hz
  have h3 := weighted_det_dvd A B U V W ((x-w)*z) ((y-w)*x) ((z-w)*y) hAB hx hy hz
  have he1 : weightedDet U V W (x-w) (y-w) (z-w) = vandermondeFour x y z w*(x+y+z+w) := by
    dsimp [weightedDet,vandermondeFour,U,V,W]
    ring
  have he2 : weightedDet U V W (w^3-x^3) (w^3-y^3) (w^3-z^3) = vandermondeFour x y z w*(x*y*z+x*y*w+x*z*w+y*z*w) := by
    dsimp [weightedDet,vandermondeFour,U,V,W]
    ring
  have h3a : A^2*B ∣ U*W^2*(y-w)*x+W*V^2*(x-w)*z+V*U^2*(z-w)*y-U*V^2*(z-w)*x-V*W^2*(x-w)*y-W*U^2*(y-w)*z := by
    obtain ⟨h,hh⟩ := hAB
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    obtain ⟨b,hb⟩ := hz
    change x^2-w^2=A*u at hu
    change y^2-w^2=B*v at hv
    change z^2-w^2=B*b at hb
    refine ⟨h*u*b^2*(y-w)*x+h^2*b*v^2*(x-w)*z+v*u^2*(z-w)*y-h*u*v^2*(z-w)*x-h^2*v*b^2*(x-w)*y-b*u^2*(y-w)*z,?_⟩
    dsimp [U,V,W]
    rw [hu,hv,hb,hh]
    ring
  have he3 : U*W^2*(y-w)*x+W*V^2*(x-w)*z+V*U^2*(z-w)*y-U*V^2*(z-w)*x-V*W^2*(x-w)*y-W*U^2*(y-w)*z = vandermondeFour x y z w*(x*y+x*z+x*w+y*z+y*w+z*w+2*w^2) := by
    dsimp [U,V,W,vandermondeFour]
    ring
  exact ⟨he1 ▸ h1,he2 ▸ h2,he3 ▸ h3a⟩

-- If A B | Δ and A² B | Δ times several factors, their gcd with A
-- removes the extraneous factors from the divisibility bound.
private theorem sharpened_gap_gcd (A B P S T U : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hP : A*B ∣ P) (hS : A^2*B ∣ P*S) (hT : A^2*B ∣ P*T) (hU : A^2*B ∣ P*U) :
    A^2*B ∣ P*Nat.gcd A (Nat.gcd S (Nat.gcd T U)) := by
  obtain ⟨d,hd⟩ := hP
  have cancel (t : ℕ) (ht : A^2*B ∣ P*t) : A ∣ t*d := by
    obtain ⟨c,hc⟩ := ht
    rw [hd] at hc
    refine ⟨c,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hB)
    nlinarith only [hc]
  have hs := cancel S hS
  have ht := cancel T hT
  have hu := cancel U hU
  have hg1 := Nat.dvd_gcd ht hu
  rw [Nat.gcd_mul_right] at hg1
  have hg2 := Nat.dvd_gcd hs hg1
  rw [Nat.gcd_mul_right] at hg2
  have hg3 := Nat.dvd_gcd (dvd_mul_right A d) hg2
  rw [Nat.gcd_mul_right] at hg3
  obtain ⟨c,hc⟩ := hg3
  refine ⟨c,?_⟩
  rw [hd]
  calc
    A*B*d*Nat.gcd A (Nat.gcd S (Nat.gcd T U)) = A*B*(Nat.gcd A (Nat.gcd S (Nat.gcd T U))*d) := by ring
    _ = A*B*(A*c) := by rw [hc]
    _ = A^2*B*c := by ring


private def rootGapProd (x y z w : ℕ) := (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)
private def rootSumProd (x y z w : ℕ) := (x+y)*(x+z)*(x+w)*(y+z)*(y+w)*(z+w)
private def factorialDifferenceProd (A B C D : ℕ) := (B-A)*(C-A)*(D-A)*(C-B)*(D-B)*(D-C)
private def rootSymGcd (A x y z w : ℕ) :=
  Nat.gcd A (Nat.gcd (x+y+z+w)
    (Nat.gcd (x*y*z+x*y*w+x*z*w+y*z*w) (x*y+x*z+x*w+y*z+y*w+z*w+2*w^2)))

private theorem factorial_higher_vandermonde (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N) :
    i.factorial^2*j.factorial ∣ rootGapProd x y z w * rootSymGcd i.factorial x y z w := by
  have hxy := ordered_roots hi hij hx hy
  have hyz := ordered_roots (by omega : 1 ≤ j) hjk hy hz
  have hzw := ordered_roots (by omega : 1 ≤ k) hkl hz hw
  have hxz := hxy.trans' hyz
  have hxw := hxz.trans' hzw
  have hyw := hyz.trans' hzw
  have hp : (rootGapProd x y z w : ℤ)=vandermondeFour x y z w := by
    dsimp [rootGapProd,vandermondeFour]
    push_cast [Nat.cast_sub hxy.le,Nat.cast_sub hxz.le,Nat.cast_sub hxw.le,Nat.cast_sub hyz.le,Nat.cast_sub hyw.le,Nat.cast_sub hzw.le]
    rfl
  have hP0 := square_factorial_four_dvd i j k l x y z w N hij hjk hkl hx hy hz hw
  have hP : i.factorial*j.factorial ∣ rootGapProd x y z w := by
    have hP0' : ((i.factorial:ℤ)*(j.factorial:ℤ)) ∣ vandermondeFour x y z w := hP0
    rw [←hp] at hP0'
    exact_mod_cast hP0'
  have dij : (i.factorial : ℤ) ∣ (j.factorial : ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial hij.le
  have djl : (j.factorial : ℤ) ∣ (l.factorial : ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial (hjk.trans hkl).le
  have djk : (j.factorial : ℤ) ∣ (k.factorial : ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial hjk.le
  have dil := dij.trans djl
  zify at hx hy hz hw
  have hu : (i.factorial:ℤ) ∣ (x:ℤ)^2-(w:ℤ)^2 := by
    rw [show (x:ℤ)^2-(w:ℤ)^2=(l.factorial:ℤ)-(i.factorial:ℤ) by linarith]
    exact dvd_sub dil (dvd_refl _)
  have hv : (j.factorial:ℤ) ∣ (y:ℤ)^2-(w:ℤ)^2 := by
    rw [show (y:ℤ)^2-(w:ℤ)^2=(l.factorial:ℤ)-(j.factorial:ℤ) by linarith]
    exact dvd_sub djl (dvd_refl _)
  have hh : (j.factorial:ℤ) ∣ (z:ℤ)^2-(w:ℤ)^2 := by
    rw [show (z:ℤ)^2-(w:ℤ)^2=(l.factorial:ℤ)-(k.factorial:ℤ) by linarith]
    exact dvd_sub djl djk
  obtain ⟨hS,hT,hU⟩ := higher_vandermonde_dvd (i.factorial:ℤ) (j.factorial:ℤ) x y z w dij hu hv hh
  rw [←hp] at hS hT hU
  exact sharpened_gap_gcd _ _ _ _ _ _ (Nat.factorial_pos _) (Nat.factorial_pos _) hP
    (by exact_mod_cast hS) (by exact_mod_cast hT) (by exact_mod_cast hU)

private theorem factorial_higher_size (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N) :
    i.factorial^2*j.factorial * rootSumProd x y z w ≤
      rootSymGcd i.factorial x y z w * factorialDifferenceProd i.factorial j.factorial k.factorial l.factorial := by
  have hxy := ordered_roots hi hij hx hy
  have hyz := ordered_roots (by omega : 1 ≤ j) hjk hy hz
  have hzw := ordered_roots (by omega : 1 ≤ k) hkl hz hw
  have hxy' : 0 < x-y := by omega
  have hxz' : 0 < x-z := by omega
  have hxw' : 0 < x-w := by omega
  have hyz' : 0 < y-z := by omega
  have hyw' : 0 < y-w := by omega
  have hzw' : 0 < z-w := by omega
  have hg : 0 < rootSymGcd i.factorial x y z w := by
    unfold rootSymGcd
    exact Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos _)
  have hp : 0 < rootGapProd x y z w := by unfold rootGapProd; positivity
  have hd := factorial_higher_vandermonde i j k l x y z w N hi hij hjk hkl hx hy hz hw
  have hl := Nat.le_of_dvd (Nat.mul_pos hp hg) hd
  have sqGap (a b u v : ℕ) (hab : b ≤ a) (he : a^2+u=b^2+v) : (a-b)*(a+b)=v-u := by
    have h := Nat.pow_le_pow_left hab 2
    have hsub : u ≤ v := by omega
    zify [hab,hsub] at he ⊢
    nlinarith only [he]
  have h1 := sqGap x y i.factorial j.factorial hxy.le (hx.trans hy.symm)
  have h2 := sqGap x z i.factorial k.factorial (by omega) (hx.trans hz.symm)
  have h3 := sqGap x w i.factorial l.factorial (by omega) (hx.trans hw.symm)
  have h4 := sqGap y z j.factorial k.factorial hyz.le (hy.trans hz.symm)
  have h5 := sqGap y w j.factorial l.factorial (by omega) (hy.trans hw.symm)
  have h6 := sqGap z w k.factorial l.factorial hzw.le (hz.trans hw.symm)
  have hprod : rootGapProd x y z w * rootSumProd x y z w =
      factorialDifferenceProd i.factorial j.factorial k.factorial l.factorial := by
    unfold rootGapProd rootSumProd factorialDifferenceProd
    calc
      (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)*((x+y)*(x+z)*(x+w)*(y+z)*(y+w)*(z+w)) =
        ((x-y)*(x+y))*((x-z)*(x+z))*((x-w)*(x+w))*((y-z)*(y+z))*((y-w)*(y+w))*((z-w)*(z+w)) := by ring
      _ = _ := by rw [h1,h2,h3,h4,h5,h6]
  calc
    i.factorial^2*j.factorial*rootSumProd x y z w ≤
      (rootGapProd x y z w*rootSymGcd i.factorial x y z w)*rootSumProd x y z w := Nat.mul_le_mul_right _ hl
    _ = rootSymGcd i.factorial x y z w*(rootGapProd x y z w*rootSumProd x y z w) := by ring
    _ = _ := by rw [hprod]


private theorem count_four (N : ℕ) (h : 3 < a N) :
    ∃ i j k l x y z w : ℕ, 1 ≤ i ∧ i < j ∧ j < k ∧ k < l ∧
      x^2+i.factorial=N ∧ y^2+j.factorial=N ∧ z^2+k.factorial=N ∧ w^2+l.factorial=N := by
  let s := ((Finset.range (N.sqrt + 1) ×ˢ Finset.Icc 1 N).filter
    fun p : ℕ × ℕ => p.1^2 + p.2.factorial = N)
  have hs (p : ℕ × ℕ) (hp : p ∈ s) : 1 ≤ p.2 ∧ p.1^2+p.2.factorial=N := by
    simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    exact ⟨hp.1.2.1, hp.2⟩
  have hinj : Set.InjOn Prod.snd (↑s : Set (ℕ × ℕ)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hij
    change i = j at hij
    subst j
    have hxe := (hs _ hx).2
    have hye := (hs _ hy).2
    have heq : x^2 = y^2 := by simp at hxe hye; omega
    exact Prod.ext ((sq_eq_sq₀ (Nat.zero_le x) (Nat.zero_le y)).mp heq) rfl
  let t := s.image Prod.snd
  have ht : 4 ≤ t.card := by
    rw [show t.card = s.card from Finset.card_image_of_injOn hinj]
    change 3 < s.card at h
    omega
  obtain ⟨u, hus, huc⟩ := Finset.exists_subset_card_eq ht
  let f := u.orderEmbOfFin huc
  have repr (r : Fin 4) : ∃ x : ℕ, 1 ≤ f r ∧ x^2+(f r).factorial=N := by
    have hmem : f r ∈ t := hus (Finset.orderEmbOfFin_mem u huc r)
    obtain ⟨p,hp,hpr⟩ := Finset.mem_image.mp hmem
    refine ⟨p.1, ?_⟩
    rw [← hpr]
    exact hs p hp
  obtain ⟨x,hi,hx⟩ := repr 0
  obtain ⟨y,_,hy⟩ := repr 1
  obtain ⟨z,_,hz⟩ := repr 2
  obtain ⟨w,_,hw⟩ := repr 3
  exact ⟨f 0,f 1,f 2,f 3,x,y,z,w,hi,
    f.strictMono (by decide : (0 : Fin 4) < 1),
    f.strictMono (by decide : (1 : Fin 4) < 2),
    f.strictMono (by decide : (2 : Fin 4) < 3),hx,hy,hz,hw⟩

namespace OMA.R_oeis_a358074_R2

def H1 : Prop :=
  ∀ i j k l x y z w N : ℕ,
    1 ≤ i → i < j → j < k → k < l →
    x^2 + i.factorial = N → y^2 + j.factorial = N →
    z^2 + k.factorial = N → w^2 + l.factorial = N →
    18 < j → l < 2*j → 4*N ≤ j.factorial^2 + 4 →
    ¬ (4*(x-y) ≤ j ∧ k = j+1) →
    ¬ (i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2 ∧
      (k.factorial-j.factorial)^4 < (l.factorial-j.factorial)^3) →
    w = 0 →
    (∀ p : ℕ, p.Prime → 2*p ≤ l → 2*p+3 ≤ l) →
    ¬ (j = i+1 ∨ k = j+1) → ¬ (j-i ≤ 4 ∧ k-j ≤ 4) → l ≠ k+1 →
    False

def H2 : Prop :=
  ∀ i j k l x y z w N : ℕ,
    1 ≤ i → i < j → j < k → k < l →
    x^2 + i.factorial = N → y^2 + j.factorial = N →
    z^2 + k.factorial = N → w^2 + l.factorial = N →
    18 < j → l < 2*j → 4*N ≤ j.factorial^2 + 4 →
    ¬ (4*(x-y) ≤ j ∧ k = j+1) →
    ¬ (i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2 ∧
      (k.factorial-j.factorial)^4 < (l.factorial-j.factorial)^3) →
    0 < w →
    (∀ m : ℕ, m = k ∨ m = l →
      let q := m.factorial/j.factorial-1
      let d := x-y
      j.factorial ≤ (q*d+1)*(i.factorial+d^2+d*(q*d+1))) →
    (let gaps := (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)
     let g := Nat.gcd i.factorial (Nat.gcd (x+y+z+w)
       (Nat.gcd (x*y*z+x*y*w+x*z*w+y*z*w) (x*y+x*z+x*w+y*z+y*w+z*w+2*w^2)))
     i.factorial^2*j.factorial ∣ gaps*g) →
    False

section

private theorem four_residual (h1 : H1) (h2 : H2) (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N)
    (hj : 18 < j) (hl : l < 2*j) (hsize : 4*N ≤ j.factorial^2+4)
    (hadj : ¬ (4*(x-y) ≤ j ∧ k = j+1))
    (hsep : ¬ (i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2 ∧
      (k.factorial-j.factorial)^4 < (l.factorial-j.factorial)^3))
    (hzero : w = 0 → ∀ p : ℕ, p.Prime → 2*p ≤ l → 2*p+3 ≤ l)
    (hza : ¬ (w = 0 ∧ (j = i+1 ∨ k = j+1)))
    (hclose : ¬ (w = 0 ∧ j-i ≤ 4 ∧ k-j ≤ 4))
    (hpen : ¬ (w = 0 ∧ l = k+1))
    (hcost : ∀ m : ℕ, m = k ∨ m = l →
      let q := m.factorial/j.factorial-1
      let d := x-y
      j.factorial ≤ (q*d+1)*(i.factorial+d^2+d*(q*d+1)))
    (hsymDvd : i.factorial^2*j.factorial ∣ rootGapProd x y z w * rootSymGcd i.factorial x y z w) :
    False := by
  by_cases hw0 : w = 0
  · exact h1 i j k l x y z w N hi hij hjk hkl hx hy hz hw hj hl hsize hadj hsep hw0 (hzero hw0)
      (fun h => hza ⟨hw0, h⟩) (fun h => hclose ⟨hw0, h⟩) (fun h => hpen ⟨hw0, h⟩)
  · exact h2 i j k l x y z w N hi hij hjk hkl hx hy hz hw hj hl hsize hadj hsep
      (Nat.pos_of_ne_zero hw0) hcost (by simpa only [rootGapProd, rootSymGcd] using hsymDvd)

private theorem exclude_four (h1 : H1) (h2 : H2) (i j k l x y z w N : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hx : x^2+i.factorial=N) (hy : y^2+j.factorial=N)
    (hz : z^2+k.factorial=N) (hw : w^2+l.factorial=N) : False := by
  have hl := factorial_index_bound i j l x y w N hi hij hx hy hw
  by_cases hj : j ≤ 18
  · exact exclude_small_four i j k l x y z w N hi hij hjk hkl hj hl hx hy hz hw
  have hlarge : 11 ≤ j := by omega
  by_cases hadj : 4*(x-y) ≤ j ∧ k = j+1
  · exact next_index_small_gap i j x y z N hi hij hlarge hadj.1 hx hy (by simpa [hadj.2] using hz)
  have hsize := factorial_pair_size i j x y N hi hij hx hy
  have hcostK := factorial_gap_cost i j k x y z N hi hij hjk hx hy hz
  have hcostL := factorial_gap_cost i j l x y w N hi hij (hjk.trans hkl) hx hy hw
  have ⟨hlattice3, hlattice4⟩ := factorial_normalized_gaps i j k l x y z w N hi hij hjk hkl hx hy hz hw
  have hsymDvd := factorial_higher_vandermonde i j k l x y z w N hi hij hjk hkl hx hy hz hw
  have hsymSize := factorial_higher_size i j k l x y z w N hi hij hjk hkl hx hy hz hw
  by_cases hsep : i.factorial ≤ (k.factorial/j.factorial-1)*(x-y)^2 ∧
      (k.factorial-j.factorial)^4 < (l.factorial-j.factorial)^3
  · exact (not_le_of_gt hsep.2) (factorial_ratio_separation i j k l x y z w N hi hij hjk hx hy hz hw hsep.1)
  -- Eliminate the zero-root branch whenever a prime lies within two of l/2.
  by_cases hnear : w = 0 ∧ ∃ p : ℕ, p.Prime ∧ 2*p ≤ l ∧ l ≤ 2*p+2
  · obtain ⟨hw0,p,hp,hpl,hpl'⟩ := hnear
    have he : N = l.factorial := by simpa [hw0] using hw.symm
    exact exclude_zero_near_double_prime p i j k l x hp hi hij hjk hkl hpl hpl' (hx.trans he)
  have hzero (hw0 : w = 0) : ∀ p : ℕ, p.Prime → 2*p ≤ l → 2*p+3 ≤ l := by
    intro p hp hpl
    have he : N = l.factorial := by simpa [hw0] using hw.symm
    have hpi := zero_root_prime_bound i l x hi (hx.trans he) p hp hpl
    omega
  by_cases hza : w = 0 ∧ (j=i+1 ∨ k=j+1)
  · have he : N = l.factorial := by simpa [hza.1] using hw.symm
    have hmin : 4 ≤ i := zero_root_prime_bound i l x hi (hx.trans he) 2 Nat.prime_two (by omega)
    rcases hza.2 with h | h
    · exact zero_root_no_adjacent i l x y (by omega) (by omega) (hx.trans he) (by simpa [←h] using hy.trans he)
    · exact zero_root_no_adjacent j l y z (by omega) (by omega) (hy.trans he) (by simpa [←h] using hz.trans he)
  by_cases hclose : w = 0 ∧ j-i ≤ 4 ∧ k-j ≤ 4
  · have he : N = l.factorial := by simpa [hclose.1] using hw.symm
    exact zero_root_no_close_triple i j k l x y z (by omega) hij hjk hkl hclose.2.1 hclose.2.2
      (hx.trans he) (hy.trans he) (hz.trans he)
  by_cases hpen : w = 0 ∧ l=k+1
  · have he : N = l.factorial := by simpa [hpen.1] using hw.symm
    have hkt : k-1+1=k := by omega
    have hlt : k-1+2=l := by omega
    exact zero_root_no_penultimate (k-1) z (by omega) (by rw [hkt,hlt]; exact hz.trans he)
  have hcommonIJ (p r : ℕ) (hp : p.Prime) (ha : p^(2*r+1) ∣ i.factorial)
      (ha' : ¬ p^(2*r+2) ∣ i.factorial) (hN : p^(2*r+1) ∣ N) :=
    factorial_odd_common_ratio i j N x y p r hp hi hij ha ha' hN hx hy
  have hcommonJK (p r : ℕ) (hp : p.Prime) (ha : p^(2*r+1) ∣ j.factorial)
      (ha' : ¬ p^(2*r+2) ∣ j.factorial) (hN : p^(2*r+1) ∣ N) :=
    factorial_odd_common_ratio j k N y z p r hp (by omega) hjk ha ha' hN hy hz
  have hcommonKL (p r : ℕ) (hp : p.Prime) (ha : p^(2*r+1) ∣ k.factorial)
      (ha' : ¬ p^(2*r+2) ∣ k.factorial) (hN : p^(2*r+1) ∣ N) :=
    factorial_odd_common_ratio k l N z w p r hp (by omega) hkl ha ha' hN hz hw
  have hprodI (hw0 : w = 0) (s : Finset ℕ)
      (hs : ∀ p ∈ s, p.Prime ∧ padicValNat p i.factorial % 2 = 1) :=
    odd_prime_product_bound s i l x hi (by omega) (hx.trans (by simpa [hw0] using hw.symm)) hs
  -- For each prime of odd valuation in any earlier factorial, the final
  -- root cannot carry the next square power if the valuation has increased.
  have hvi (p r : ℕ) (hp : p.Prime) (ha : p^(2*r+1) ∣ i.factorial)
      (ha' : ¬ p^(2*r+2) ∣ i.factorial) (hb : p^(2*r+2) ∣ l.factorial) :=
    odd_valuation_obstructs p r i.factorial l.factorial x w N hp ha ha' hb hx hw
  have hvj (p r : ℕ) (hp : p.Prime) (ha : p^(2*r+1) ∣ j.factorial)
      (ha' : ¬ p^(2*r+2) ∣ j.factorial) (hb : p^(2*r+2) ∣ l.factorial) :=
    odd_valuation_obstructs p r j.factorial l.factorial y w N hp ha ha' hb hy hw
  have hvk (p r : ℕ) (hp : p.Prime) (ha : p^(2*r+1) ∣ k.factorial)
      (ha' : ¬ p^(2*r+2) ∣ k.factorial) (hb : p^(2*r+2) ∣ l.factorial) :=
    odd_valuation_obstructs p r k.factorial l.factorial z w N hp ha ha' hb hz hw
  have hdiv := square_factorial_four_dvd i j k l x y z w N hij hjk hkl hx hy hz hw
  have hcost (m : ℕ) (hm : m = k ∨ m = l) :
      let q := m.factorial/j.factorial-1
      let d := x-y
      j.factorial ≤ (q*d+1)*(i.factorial+d^2+d*(q*d+1)) := by
    rcases hm with rfl | rfl
    · exact hcostK
    · exact hcostL
  exact four_residual h1 h2 i j k l x y z w N hi hij hjk hkl hx hy hz hw
    (lt_of_not_ge hj) hl hsize hadj hsep hzero hza hclose hpen hcost hsymDvd

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358074.main := by
  intro h1 h2
  intro N _
  by_contra! h
  obtain ⟨i,j,k,l,x,y,z,w,hi,hij,hjk,hkl,hx,hy,hz,hw⟩ := count_four N h
  exact exclude_four h1 h2 i j k l x y z w N hi hij hjk hkl hx hy hz hw

end OMA.R_oeis_a358074_R2
