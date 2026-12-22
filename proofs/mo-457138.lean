import OMAStatements.S_mo_457138

-- Credit: @RoaringRagnar (first solve); this shorter version by @alan-phobos-claude.
open Polynomial OMA.S_mo_457138
namespace M457
noncomputable section

def L (h w : ℂ) (f : ℂ[X]) := (1+C h*X-X^2)*derivative f-C w*X*f

lemma lc (h w a : ℂ) (f : ℂ[X]) : L h w (C a*f) = C a*L h w f := by
  simp only [L,derivative_mul,derivative_C,zero_mul,zero_add]; ring

lemma lp (h u v : ℂ) (f g : ℂ[X]) :
    L h (u+v) (f*g) = L h u f*g + f*L h v g := by
  simp only [L,derivative_mul,map_add]; ring

def J (h w : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => L h (w+n) (J h w n)

abbrev B (h : ℂ) := J h (-1)
def b (h : ℂ) (n : ℕ) := (B h n).eval 0

lemma bt (h : ℂ) : B h 2 = 1+C h*X-X^2 := by norm_num [B,J,L]

open Finset in
lemma jp (h : ℂ) (n : ℕ) : J h (-2) n =
    ∑ i ∈ range (n+1), n.choose i • (B h i * B h (n-i)) := by
  induction n with
  | zero => simp [B,J]
  | succ n ih =>
    let F : ℂ[X] →+ ℂ[X] :=
      { toFun := L h (-2+(n:ℂ))
        map_zero' := by simp [L]
        map_add' := by intro f g; simp only [L,map_add]; ring }
    change F (J h (-2) n) = _
    rw [ih,map_sum,sum_choose_succ_nsmul (fun i j => B h i*B h j) n, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [map_nsmul, ← smul_add]
    apply congrArg (fun z : ℂ[X] => n.choose i • z)
    have e : i≤n := by simpa using hi
    change L h (-2+(n:ℂ)) _ = _
    rw [show (-2:ℂ)+n=((-1:ℂ)+i)+(-1+((n-i:ℕ):ℂ)) by rw [Nat.cast_sub e]; ring,
      lp, show n+1-i=(n-i)+1 by omega]
    exact add_comm _ _

lemma sq (h : ℂ) (k : ℕ) : J h (-2) (k+3) = C (2*h)*B h (k+2) := by
  induction k with
  | zero =>
    have e : J h (-2) 2 = C 2*(1+C h*X) := by
      norm_num [J,L,derivative_mul,C_ofNat] <;> ring
    change L h (-2+2) (J h (-2) 2) = C (2*h)*B h 2
    rw [e,bt]
    norm_num [L,derivative_mul,map_mul,C_ofNat] <;> ring
  | succ k ih =>
    change L h (-2+(k+3:ℕ)) (J h (-2) (k+3)) = C (2*h)*L h (-1+(k+2:ℕ)) _
    rw [ih,lc,show (-2:ℂ)+(k+3:ℕ) = -1+(k+2:ℕ) by push_cast; ring]

def V (n : ℕ) (v : ℕ → ℂ) := ∑ j : Fin n,
  if 2 ≤ j.val ∧ j.val+2 ≤ n then (n.choose j.val : ℂ)*v j.val*v (n-j.val) else 0

open Finset in
lemma br (h : ℂ) (k : ℕ) :
    2*b h (k+3)+V (k+3) (b h) = 2*h*b h (k+2) := by
  let n := k+3
  have e := congrArg (eval 0) (jp h n)
  rw [show n=k+3 from rfl,sq] at e
  simp only [eval_finsetSum,nsmul_eq_mul,eval_mul,eval_natCast,eval_C,← mul_assoc] at e
  change 2*h*b h (k+2) = ∑ j ∈ range (n+1), (n.choose j : ℂ)*b h j*b h (n-j) at e
  rw [sum_range_succ] at e
  have z : b h 0=1 := by simp [b,B,J]
  have o : b h 1=0 := by simp [b,B,J,L]
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,z,mul_one] at e
  have s (j : ℕ) (hj : j ∈ range n) :
      (n.choose j : ℂ)*b h j*b h (n-j) = (if j=0 then b h n else 0) +
      (if 2≤j ∧ j+2≤n then (n.choose j : ℂ)*b h j*b h (n-j) else 0) := by
    have := mem_range.mp hj
    split_ifs with hz ha ha
    · omega
    · subst j; simp [z]
    · simp
    · rcases (show j=1 ∨ n-j=1 by omega) with hh|hh <;> simp [hh,o]
  rw [sum_congr rfl s,sum_add_distrib] at e
  simp only [sum_ite_eq',mem_range,show 0<n by dsimp [n]; omega,if_true] at e
  unfold V
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if 2≤j ∧ j+2≤n then (n.choose j:ℂ)*b h j*b h (n-j) else 0)]
  change 2*b h n + _ = _
  linear_combination -e

def E (t : ℂ) (n : ℕ) := (p n).eval₂ (algebraMap ℝ ℂ) t

lemma er (t : ℂ) (n : ℕ) (hn : 3 ≤ n) :
    E t n = E t (n-1) + (t/2)*V n (E t) := by
  unfold E; conv_lhs => rw [p, dif_neg (by omega)]
  simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_finsetSum,V]
  simp [apply_ite,eval₂_mul] <;> first | left; ring | ring

open Complex
def S (f : ℂ[X]) := ∀ x : ℂ, 0≤x.im → f.eval x ≠ 0

lemma lg {f : ℂ[X]} (hd : 0<f.natDegree) (hs : S f) {x : ℂ} (hx : 0≤x.im) :
    (f.derivative.eval x / f.eval x).im < 0 := by
  rw [(IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero (hs x hx)]
  have hr : f.roots ≠ 0 := (IsAlgClosed.splits f).roots_ne_zero (by simpa using hd.ne')
  have ht (v : ℂ) (hv : v ∈ f.roots) : (1 / (x-v)).im < 0 := by
    have hv' : v.im < 0 := by
      by_contra! hh; exact hs v hh (isRoot_of_mem_roots hv)
    have hp : 0 < (x-v).im := by simpa using sub_pos.mpr (lt_of_lt_of_le hv' hx)
    have hn : x-v ≠ 0 := by rintro h; simp [h] at hp
    rw [one_div,inv_im]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) (normSq_pos.mpr hn)
  generalize e : f.roots = s at hr ht ⊢
  clear e
  induction s using Multiset.induction with
  | empty => contradiction
  | cons v s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,add_im]
    have hv := ht v (Multiset.mem_cons_self _ _)
    by_cases h : s=0
    · simpa [h] using hv
    · have := ih h (fun z hz => ht z (Multiset.mem_cons_of_mem hz)); linarith

lemma ng {x h : ℂ} (hh : h.im<0) (hx : 0≤x.im) : (x⁻¹+h-x).im<0 := by
  change x⁻¹.im+h.im-x.im<0
  rw [inv_im]
  have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (normSq_nonneg x)
  linarith

lemma st (h : ℂ) (hh : h.im < 0) (k : ℕ) (hk : 0<k)
    {f : ℂ[X]} (hd : 0<f.natDegree) (hs : S f) : S (L h k f) := by
  intro x hx he
  have hl := lg hd hs hx
  simp only [L,eval_sub,eval_mul,eval_add,eval_one,eval_C,eval_X,eval_pow] at he
  by_cases hx0 : x=0
  · subst x; simp at he; simp [he] at hl
  let b := x⁻¹+h-x
  have hb : b.im < 0 := ng hh hx
  have hb0 : b≠0 := by rintro e; simp [e] at hb
  have hv : x*b=1+h*x-x^2 := by dsimp [b]; field_simp
  have e : f.derivative.eval x / f.eval x = (k:ℂ)/b := by
    apply (div_eq_div_iff (hs x hx) hb0).mpr
    apply mul_left_cancel₀ hx0
    linear_combination (norm := ring_nf) he + (f.derivative.eval x)*hv
  have hp : 0 < ((k:ℂ)/b).im := by
    rw [div_eq_mul_inv,mul_im,inv_im]; simp only [natCast_re,natCast_im,zero_mul,add_zero]
    exact mul_pos (by exact_mod_cast hk) (div_pos (neg_pos.mpr hb) (normSq_pos.mpr hb0))
  rw [e] at hl; linarith

lemma ast (h : ℂ) (hh : h.im < 0) (k : ℕ) :
    B h 2 ∣ B h (k+2) ∧ S (B h (k+2)) := by
  induction k with
  | zero =>
    refine ⟨dvd_rfl, ?_⟩
    change S (B h 2)
    rw [bt]
    intro x hx he
    simp only [eval_sub,eval_add,eval_one,eval_mul,eval_C,eval_X,eval_pow] at he
    have hx0 : x≠0 := by rintro rfl; simp at he
    have hz : x⁻¹+h-x=0 := by field_simp; linear_combination he
    simpa [hz] using ng hh hx
  | succ k ih =>
    change B h 2 ∣ L h (-1+(k+2:ℕ)) (B h (k+2)) ∧ S (L h (-1+(k+2:ℕ)) _)
    rw [show (-1:ℂ)+(k+2:ℕ)=(k+1:ℕ) by push_cast; ring]
    constructor
    · unfold L; rw [← bt h]
      exact dvd_sub ⟨_,rfl⟩ (dvd_mul_of_dvd_right ih.1 _)
    · refine st h hh (k+1) (by omega) ?_ ih.2
      have u := natDegree_le_of_dvd ih.1 (by intro e; simpa [e] using ih.2 0 (by simp))
      rw [bt] at u
      have hc : ((1+C h*X-X^2 : ℂ[X]).coeff 2) ≠ 0 := by simp [coeff_sub,coeff_add,coeff_one]
      exact lt_of_lt_of_le (by norm_num) ((le_natDegree_of_ne_zero hc).trans u)

lemma sc (h t : ℂ) (ht : t*h^2 = -1) (n : ℕ) (hn : 2≤n) :
    h^n*E t n = h^2*b h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n; · omega
    rcases n with _|n; · omega
    rcases n with _|k
    · simp [E,p,b,bt]
    let n := k+3
    change h^n*E t n = h^2*b h n
    have s : h^n * V n (E t) = h^4 * V n (b h) := by
      unfold V; rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; split_ifs with hj
      · have d : j.val+(n-j.val)=n := by omega
        calc
          _ = (n.choose j.val:ℂ)*(h^j.val*E t j.val)*(h^(n-j.val)*E t (n-j.val)) := by
            rw [show h^n=h^j.val*h^(n-j.val) by rw [← pow_add,d]]; ring
          _ = _ := by
            rw [ih j.val (by change _<n; omega) hj.1,ih (n-j.val) (by change _<n; omega) (by omega)]; ring
      · ring
    have prev := ih (k+2) (by omega) (by omega)
    have hp : h^n * E t (n-1) = h^3*b h (k+2) := by
      rw [show n-1=k+2 from rfl,show h^n = h*h^(k+2) from pow_succ' h _,mul_assoc,prev]; ring
    have hb := br h k
    change 2*b h n + V n (b h) = 2*h*b h (k+2) at hb
    rw [er t n (by dsimp [n]; omega),mul_add,hp,show h^n*(t/2*V n (E t)) = t/2*(h^n*V n (E t)) by ring,s]
    linear_combination (norm := ring_nf) -(h^2/2)*hb + (h^2*V n (b h)/2)*ht

lemma par {t : ℂ} (ht : t.im ≠ 0) : ∃ h : ℂ, h.im < 0 ∧ t*h^2 = -1 := by
  have ht0 : t≠0 := by rintro rfl; simp at ht
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(t⁻¹)) (by decide : 0 < 2)
  have hi : v.im ≠ 0 := by
    intro e
    have q := congrArg Complex.im hv
    simp only [pow_two,mul_im,e,mul_zero,zero_mul,add_zero,neg_im,inv_im] at q
    have := normSq_pos.mpr ht0
    apply ht; field_simp at q; linarith
  have he : t*v^2 = -1 := by rw [hv]; simp [ht0]
  rcases lt_or_gt_of_ne hi with hl|hg
  · exact ⟨v,hl,he⟩
  · exact ⟨-v,by simpa, by simpa using he⟩

end
end M457
open M457

theorem OMA.solution : type_of% @OMA.S_mo_457138.main := by
  intro n hn
  by_cases he : n=1
  · subst n; simp [p]
  obtain ⟨k,hk⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  apply splits_iff_card_roots.mp
  apply Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro t ht
  have ez : E t n = 0 := by simpa only [E,← eval_map,IsRoot] using (isRoot_of_mem_roots ht)
  by_cases hr : t.im=0
  · exact ⟨t.re,Complex.ext (by simp) (by simpa using hr.symm)⟩
  obtain ⟨h,hh,eq⟩ := par hr
  have h0 : h≠0 := by rintro rfl; simp at hh
  have hs := sc h t eq n (by omega)
  rw [ez,mul_zero] at hs
  have hb := (ast h hh k).2 0 (by simp)
  exact False.elim ((mul_ne_zero (pow_ne_zero _ h0) (by simpa only [hk,b] using hb : b h n ≠ 0)) hs.symm)
