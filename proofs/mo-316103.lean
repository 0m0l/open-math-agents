import OMAStatements.S_mo_316103

open OMA.S_mo_316103

namespace OMA.P_mo_316103

lemma cardInterval (X : ℕ) : Nat.card (Interval X) = 2*X-1 := by
  rw [Nat.subtype_card (Finset.Ioo (-(X:ℤ)) (X:ℤ)) (fun x => by simp [abs_lt])]
  rw [Int.card_Ioo]
  omega

lemma graphCards {a b : Block} {X Y U V : ℕ} (h : TwoWay a b X Y U V) :
    Nat.card (Roots a b X Y U V) = Nat.card (Box X Y) ∧
    Nat.card (Roots a b X Y U V) = Nat.card (Box U V) := by
  classical
  constructor
  · apply Nat.card_congr (Equiv.ofBijective (fun r : Roots a b X Y U V => r.val.1) ?_)
    constructor
    · intro ⟨⟨p,q⟩, hp⟩ ⟨⟨p',q'⟩, hp'⟩ he
      dsimp at he
      subst p'
      exact Subtype.ext (Prod.ext rfl ((h.1 p).unique hp hp'))
    · intro p
      obtain ⟨q,hq⟩ := (h.1 p).exists
      exact ⟨⟨(p,q),hq⟩,rfl⟩
  · apply Nat.card_congr (Equiv.ofBijective (fun r : Roots a b X Y U V => r.val.2) ?_)
    constructor
    · intro ⟨⟨p,q⟩, hp⟩ ⟨⟨p',q'⟩, hp'⟩ he
      dsimp at he
      subst q'
      exact Subtype.ext (Prod.ext ((h.2 q).unique hp hp') rfl)
    · intro q
      obtain ⟨p,hp⟩ := (h.2 q).exists
      exact ⟨⟨(p,q),hp⟩,rfl⟩

lemma elim {X : ℕ} {R : Type} {f : R → Interval X} (hf : Function.Surjective f) :
    EliminantBound f := by
  classical
  intro p hp he
  let s := (Finset.Ioo (-(X:ℤ)) (X:ℤ)).map ⟨(fun x : ℤ => (x:ℚ)),Int.cast_injective⟩
  have hs : s.card = 2*X-1 := by
    simp only [s, Finset.card_map, Int.card_Ioo]
    omega
  rw [← hs]
  apply Polynomial.card_le_degree_of_subset_roots
  intro q hq
  have hq' : q ∈ s := hq
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hq'
  have hz' : |z| < (X:ℤ) := by simpa [abs_lt] using hz
  obtain ⟨r,hr⟩ := hf ⟨z,hz'⟩
  apply (Polynomial.mem_roots hp).2
  change p.eval (z:ℚ) = 0
  simpa only [hr] using he r

lemma noSplit (B : ℕ) : NoQuadraticSplit ⟨1,2,B⟩ ⟨-1,-2,-(B:ℤ)⟩ := by
  rintro ⟨u,v,h⟩
  have h0 := h ![1,0,0,0]
  have h1 := h ![0,1,0,0]
  have h2 := h ![0,0,1,0]
  have h3 := h ![0,0,0,1]
  have h01 := h ![1,1,0,0]
  have h23 := h ![0,0,1,1]
  have h02 := h ![1,0,1,0]
  have h03 := h ![1,0,0,1]
  have h12 := h ![0,1,1,0]
  have h13 := h ![0,1,0,1]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at h0 h1 h2 h3 h01 h23 h02 h03 h12 h13
  clear h
  rcases h0 with ha|ha <;>
    rcases h1 with hb|hb <;>
    rcases h2 with hc|hc <;>
    rcases h3 with hd|hd <;>
    simp [ha,hb,hc,hd,mul_eq_zero] at h01 h23 h02 h03 h12 h13 <;> grind [mul_eq_zero]

lemma injectBlock {X B : ℕ} (hX : 1 ≤ X) (hB : 8*X^2 ≤ B) :
    Function.Injective (fun p : Box X X => (Block.mk 1 2 B).eval p.1.val p.2.val) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨u,hu⟩,⟨v,hv⟩⟩ he
  change 1*x+2*x*y+(B:ℤ)*y = 1*u+2*u*v+(B:ℤ)*v at he
  have hX' : (1:ℤ) ≤ X := by exact_mod_cast hX
  have hB' : 8*(X:ℤ)^2 ≤ B := by exact_mod_cast hB
  have bound (s t : ℤ) (hs : |s| < (X:ℤ)) (ht : |t| < (X:ℤ)) :
      |s*(1+2*t)| ≤ 3*(X:ℤ)^2 := by
    rw [abs_mul]
    have hh := abs_add_le (1:ℤ) (2*t)
    rw [abs_mul] at hh
    norm_num at hh
    calc
      |s| * |1+2*t| ≤ (X:ℤ)*(1+2*(X:ℤ)) := by
        gcongr
        linarith
      _ ≤ 3*(X:ℤ)^2 := by nlinarith
  have he' : (B:ℤ)*(y-v) = u*(1+2*v)-x*(1+2*y) := by linarith [he]
  have hd : |(B:ℤ)*(y-v)| ≤ 6*(X:ℤ)^2 := by
    rw [he', sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [bound x y hx hy,bound u v hu hv])
  have hyv : y = v := by
    by_contra hn
    have ha : 1 ≤ |y-v| := by
      have hh : 0 < |y-v| := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg B)] at hd
    have hh := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg B)
    nlinarith
  subst v
  have hz : (x-u)*(1+2*y) = 0 := by linarith [he]
  have hxu : x = u := by
    rcases mul_eq_zero.mp hz with hh|hh <;> omega
  subst u
  rfl

lemma grow (C d : ℕ) : ∃ m : ℕ, 0 < m ∧ C*(m+1)^d < 2^m := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num)
  have hε : (0:ℝ) < (2*(C+1:ℝ))⁻¹ := by positivity
  have hb := (h.bound hε).and (Filter.eventually_ge_atTop (2:ℕ))
  obtain ⟨n,hn,h2⟩ := hb.exists
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^d),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)] at hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  refine ⟨m,by omega,?_⟩
  rw [← div_eq_inv_mul, mul_comm (2:ℝ) _] at hn
  have hh := (le_div_iff₀ (by positivity : 0 < (C+1:ℝ)*2)).mp hn
  rw [pow_succ] at hh
  have hpos : 0 < ((m+1:ℕ):ℝ)^d := by positivity
  have hlt : (C:ℝ)*((m+1:ℕ):ℝ)^d < (2:ℝ)^m := by nlinarith
  exact_mod_cast hlt

end OMA.P_mo_316103

open OMA.P_mo_316103

theorem OMA.solution : type_of% @OMA.S_mo_316103.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b X Y U V h
    obtain ⟨h1,h2⟩ := graphCards h
    refine ⟨?_,?_,?_⟩
    · simpa [Nat.card_prod,cardInterval] using h1
    · simpa [Nat.card_prod,cardInterval] using h2
    · rw [Nat.card_prod,← h1,← h2,pow_two]
  · intro a b X Y U V hX hY hU hV h
    have zX : Interval X := ⟨0,by simpa using hX⟩
    have zY : Interval Y := ⟨0,by simpa using hY⟩
    have zU : Interval U := ⟨0,by simpa using hU⟩
    have zV : Interval V := ⟨0,by simpa using hV⟩
    refine ⟨elim ?_,elim ?_,elim ?_,elim ?_⟩
    · intro x
      obtain ⟨q,hq⟩ := (h.1 (x,zY)).exists
      exact ⟨⟨((x,zY),q),hq⟩,rfl⟩
    · intro y
      obtain ⟨q,hq⟩ := (h.1 (zX,y)).exists
      exact ⟨⟨((zX,y),q),hq⟩,rfl⟩
    · intro u
      obtain ⟨p,hp⟩ := (h.2 (u,zV)).exists
      exact ⟨⟨(p,(u,zV)),hp⟩,rfl⟩
    · intro v
      obtain ⟨p,hp⟩ := (h.2 (zU,v)).exists
      exact ⟨⟨(p,(zU,v)),hp⟩,rfl⟩
  · intro k C d
    obtain ⟨m,hm,hgrow⟩ := grow C d
    let X : ℕ := 2^m
    have hX : 1 ≤ X := one_le_pow₀ (by norm_num : 1 ≤ (2:ℕ))
    let B : ℕ := 8*X^(k+8)
    have hB : 8*X^2 ≤ B := by
      dsimp [B]
      gcongr
      omega
    have hBp : 0 < B := by dsimp [B]; positivity
    let a : Block := ⟨1,2,B⟩
    let b : Block := ⟨-1,-2,-(B:ℤ)⟩
    have hinj := injectBlock hX hB
    have hr (p q : Box X X) : IsRoot a b p q ↔ p=q := by
      constructor
      · intro hh
        apply hinj
        simp [IsRoot,a,b,Block.eval] at hh ⊢
        linarith
      · rintro rfl
        simp [IsRoot,a,b,Block.eval]
        ring
    have ht : TwoWay a b X X X X := by
      constructor <;> intro p <;> refine ⟨p,(hr p p).2 rfl,?_⟩
      · intro q hq
        exact ((hr p q).1 hq).symm
      · intro q hq
        exact (hr q p).1 hq
    have hW : Height a b X X X X = 8*X^(k+9) := by
      have hL : X ≤ B*X := by nlinarith
      have hM : 2*X*X ≤ B*X := by nlinarith
      simp only [Height,Block.height,a,b,Int.natAbs_neg,Int.natAbs_natCast]
      change max (max (1*X) (max (2*X*X) (B*X))) (max (1*X) (max (2*X*X) (B*X))) = _
      simp only [one_mul,max_eq_right hM,max_eq_right hL,max_self]
      change 8*X^(k+8)*X = _
      rw [mul_assoc,← pow_succ]
    have hlt (j : ℕ) (hj : j ≤ k+9) : X^j < 8*X^(k+9) := by
      have hh := pow_le_pow_right₀ hX hj
      have hp : 0 < X^(k+9) := by positivity
      omega
    have hpower : X^6 < 8*X^(k+9) := hlt 6 (by omega)
    have hc := (graphCards ht).1
    have hcard : X ≤ Nat.card (Roots a b X X X X) := by
      rw [hc,Nat.card_prod,cardInterval]
      have hh : X ≤ 2*X-1 := by omega
      nlinarith
    refine ⟨m,hm,a,b,?_,?_,rfl,noSplit B,ht,?_,?_,?_,?_,?_,lt_of_lt_of_le hgrow hcard⟩
    · simp [FullSupport,a,hBp.ne']
    · simp [FullSupport,b,hBp.ne']
    · change Height a b X X X X = _
      rw [hW]
      change 8*(2^m)^(k+9) = 2^(3+m*(k+9))
      rw [pow_add (2:ℕ) 3 (m*(k+9)),← pow_mul]
      norm_num
    · change X^k < Height a b X X X X
      rw [hW]
      exact hlt k (by omega)
    · change X^8 < Height a b X X X X
      rw [hW]
      exact hlt 8 (by omega)
    · change max (X^4) (X^4) < Height a b X X X X
      rw [hW,max_self]
      exact hlt 4 (by omega)
    · change max (X^4) (X^2)^3 < (Height a b X X X X)^2
      rw [hW,max_eq_left (pow_le_pow_right₀ hX (by omega : 2 ≤ 4))]
      simpa only [← pow_mul] using pow_lt_pow_left₀ hpower (by positivity) (by decide : 2 ≠ 0)
