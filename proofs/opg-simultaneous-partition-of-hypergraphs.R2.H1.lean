import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2

/-!
# A uniform one-sided bound for rainbow counts

Credit: @Deldor14. We prove a fourth-moment inequality on the product
space by exposing one variable at a time, then minorize the indicator
of a nonnegative value by a quartic polynomial.
-/

namespace RainbowDensity
open Finset OMA.S_opg_simultaneous_partition_of_hypergraphs
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

private def av (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I
private theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
private theorem nn {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)
private theorem con [Nonempty I] (x : ℝ) : av (fun _ : I => x) = x := by
  have t : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [av,sum_const,card_univ,nsmul_eq_mul]
  field_simp
private theorem add (f g : I → ℝ) :
    av (fun i => f i + g i) = av f + av g := by rw [av,sum_add_distrib,add_div]; rfl
private theorem sub (f g : I → ℝ) :
    av (fun i => f i - g i) = av f - av g := by rw [av,sum_sub_distrib,sub_div]; rfl
private theorem mul (a : ℝ) (g : I → ℝ) :
    av (fun i => a * g i) = a * av g := by rw [av,← mul_sum,mul_div_assoc]; rfl
private theorem commute (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]
private theorem avsum {A : Type} (s : Finset A) (f : A → I → ℝ) :
    av (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, av (f a) := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

private def m2 (f : I → ℝ) := av fun i => f i ^ 2
private def m4 (f : I → ℝ) := av fun i => f i ^ 4
private theorem pos2 (f : I → ℝ) : 0 ≤ m2 f := nn fun _ => sq_nonneg _
private theorem cross (a b : I → ℝ) :
    (av fun i => a i ^ 2 * b i ^ 2)^2 ≤ m4 a * m4 b := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => a i ^ 2) (fun i => b i ^ 2)
  simp only [← pow_mul] at h
  unfold m4 av
  rw [div_pow,div_mul_div_comm, sq (Fintype.card I : ℝ)]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem mixed (a b : I → ℝ) (L K : ℝ) (hL : 0 ≤ L) (hk : 16*L ≤ K)
    (ha : m4 a ≤ K * m2 a ^ 2) (hb : m4 b ≤ L * m2 b ^ 2) :
    4 * (av fun i => a i ^ 2 * b i ^ 2) ≤ K * m2 a * m2 b := by
  have hn : 0 ≤ K := by linarith
  have u := pos2 a
  have v := pos2 b
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 16 * (av fun i => a i ^ 2 * b i ^ 2)^2 := by ring
    _ ≤ 16 * (m4 a * m4 b) := by gcongr; exact cross a b
    _ ≤ 16 * (K * m2 a ^ 2 * (L * m2 b ^ 2)) := by
      have h : 0 ≤ m4 b := nn fun i => by positivity
      gcongr
    _ = 16*L * (K * m2 a ^ 2 * m2 b ^ 2) := by ring
    _ ≤ K * (K * m2 a ^ 2 * m2 b ^ 2) := by gcongr
    _ = _ := by ring

variable [Nonempty J]
private theorem bound (g : J → ℝ) (h : ∀ j, 0 ≤ g j) (j : J) :
    g j ≤ Fintype.card J * av g := by
  have hn : (Fintype.card J:ℝ) ≠ 0 := by positivity
  rw [av,mul_div_cancel₀ _ hn]
  exact single_le_sum (fun i _ => h i) (mem_univ j)

private theorem resample {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (f : (V → J) → ℝ) :
    av (fun c : V → J => av fun j => f (Function.update c v j)) = av f := by
  let T : ((V → J) × J) → ((V → J) × J) := fun p => (Function.update p.1 v p.2,p.1 v)
  have ht : Function.Involutive T := by
    rintro ⟨c,j⟩
    simp [T, Function.update_idem,Function.update_eq_self]
  have h := Fintype.sum_equiv (Function.Involutive.toPerm T ht)
    (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  suffices av (fun c : V → J => av fun j => f (Function.update c v j)) =
      av (fun c : V → J => av fun _ : J => f c) by simpa only [con] using this
  simp only [av,div_eq_mul_inv,← sum_mul,h]

private theorem second (x : ℝ) (b : J → ℝ) (h : av b = 0) :
    (av fun j => (x + b j)^2) = x^2 + av fun j => b j ^ 2 := by
  simp only [add_sq,add,con,mul (2*x),h,mul_zero,add_zero]

private theorem fourth (x : ℝ) (b : J → ℝ) (h : av b = 0) :
    (av fun j => (x + b j)^4) ≤
      x^4 + 8 * (av fun j => x^2 * b j ^ 2) + 3 * av fun j => b j ^ 4 := by
  calc
    _ ≤ av fun j => x^4 + 4*x^3*b j + 8 * (x^2 * b j^2) + 3 * b j^4 := by
      apply mono
      intro j
      nlinarith only [sq_nonneg (x*b j-b j^2)]
    _ = _ := by simp only [add,con,mul (4*x^3),mul 8,mul 3,h,mul_zero,add_zero]

private theorem combine (a : I → ℝ) (b : J → I → ℝ) (z : ∀ i, (av fun j => b j i) = 0)
    (L K : ℝ) (hL : 0 ≤ L) (hk : 16 * L ≤ K) (hr : 3 * L * Fintype.card J ≤ K)
    (ha : m4 a ≤ K * m2 a ^ 2) (hb : ∀ j, m4 (b j) ≤ L * m2 (b j) ^ 2) :
    (av fun i => av fun j => (a i + b j i)^4) ≤
      K * (av fun i => av fun j => (a i + b j i)^2)^2 := by
  let W := av fun j => m2 (b j)
  have w : 0 ≤ W := nn fun j => pos2 (b j)
  have k : 0 ≤ K := by linarith
  have e2 : (av fun i => av fun j => (a i + b j i)^2) = m2 a + W := by
    simp only [second _ _ (z _),add]
    rw [commute (fun i j => b j i ^ 2)]
    rfl
  have hm : 4 * (av fun i => av fun j => a i ^ 2 * b j i ^ 2) ≤ K * m2 a * W := by
    rw [commute,← mul]
    unfold W
    rw [← mul]
    exact mono fun j => mixed a (b j) L K hL hk ha (hb j)
  have hq : 3 * (av fun i => av fun j => b j i ^ 4) ≤ K * W * W := by
    rw [commute,← mul]
    change _ ≤ K * W * av (fun j => m2 (b j))
    rw [← mul]
    apply mono
    intro j
    have uj := pos2 (b j)
    calc
      3 * m4 (b j) ≤ 3 * (L * m2 (b j)^2) := by gcongr; exact hb j
      _ = 3 * L * m2 (b j) * m2 (b j) := by ring
      _ ≤ 3 * L * (Fintype.card J * W) * m2 (b j) := by
        gcongr
        exact bound _ (fun j => pos2 (b j)) j
      _ = 3 * L * Fintype.card J * W * m2 (b j) := by ring
      _ ≤ _ := by gcongr
  rw [e2]
  refine le_trans (mono (fun i => fourth (a i) (fun j => b j i) (z i))) ?_
  rw [add,add,mul 8,mul 3]
  unfold m4 at ha
  linarith only [ha,hm,hq]

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r]
private def localSum (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
    (X : Finset V → (V → Fin r) → ℝ) : Prop :=
  ∀ e ∈ H, (∀ c b, (∀ v ∈ e ∩ T, c v = b v) → X e c = X e b) ∧
    (d < (e ∩ T).card → ∀ c, X e c = 0)

private theorem flat (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
    (X : Finset V → (V → Fin r) → ℝ) (h : localSum H T d X) (h0 : T = ∅ ∨ d = 0) :
    m4 (fun c => ∑ e ∈ H, X e c) ≤ (16*(r:ℝ))^d * m2 (fun c => ∑ e ∈ H, X e c)^2 := by
  let c₀ : V → Fin r := fun _ => 0
  have eq (c) : (∑ e ∈ H, X e c) = ∑ e ∈ H, X e c₀ := by
    refine sum_congr rfl fun e he => ?_
    by_cases hz : d < (e ∩ T).card
    · rw [(h e he).2 hz,(h e he).2 hz]
    apply (h e he).1
    intro v hv
    have := card_pos.mpr ⟨v,hv⟩
    rcases h0 with h0|h0
    · simp [h0] at hv
    · omega
  have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hl : (1:ℝ) ≤ (16*(r:ℝ))^d := one_le_pow₀ (by linarith)
  change m4 (fun c => ∑ e ∈ H, X e c) ≤ _
  rw [show (fun c => ∑ e ∈ H, X e c) = (fun _ : V → Fin r => ∑ e ∈ H, X e c₀) from funext eq]
  simp only [m2,m4,con,← pow_mul]
  exact le_mul_of_one_le_left (by positivity) hl

omit [Fintype V] in
private theorem pieces (H : Finset (Finset V)) (S : Finset V) (v : V) (hv : v ∉ S) (d : ℕ)
    (X : Finset V → (V → Fin r) → ℝ) (h : localSum H (insert v S) (d+1) X) :
    let Y := fun e c => av fun j => X e (Function.update c v j)
    localSum H S (d+1) Y ∧
    ∀ j, localSum H S d (fun e c => X e (Function.update c v j) - Y e c) := by
  intro Y
  have eq (e) (he : e ∈ H) (c b : V → Fin r) (u : ∀ w ∈ e ∩ S, c w = b w) (j : Fin r) :
      X e (Function.update c v j) = X e (Function.update b v j) := by
    apply (h e he).1
    intro w hw
    obtain ⟨hw1,hw2⟩ := mem_inter.mp hw
    rcases mem_insert.mp hw2 with rfl|hw2
    · simp
    · have hne : w ≠ v := by rintro rfl; contradiction
      simp only [Function.update_of_ne hne, u w (mem_inter.mpr ⟨hw1,hw2⟩)]
  have ey (e) (he : e ∈ H) (c b : V → Fin r) (u : ∀ w ∈ e ∩ S, c w = b w) :
      Y e c = Y e b := congrArg av (funext (eq e he c b u))
  have vanish (e) (he : e ∈ H) (hd : d+1 < (e ∩ insert v S).card) (c) : Y e c = 0 := by
    simp only [Y,(h e he).2 hd,con]
  constructor
  · intro e he
    refine ⟨ey e he,fun hd => vanish e he (lt_of_lt_of_le hd (card_le_card ?_))⟩
    exact inter_subset_inter (Subset.refl _) (subset_insert _ _)
  · intro j e he
    refine ⟨fun c b u => by simp only [eq e he c b u,ey e he c b u],?_⟩
    intro hd c
    by_cases u : v ∈ e
    · have hs : v ∉ e ∩ S := fun q => hv (mem_inter.mp q).2
      have hh : d+1 < (e ∩ insert v S).card := by
        rw [inter_insert_of_mem u,card_insert_of_notMem hs]
        omega
      simp only [vanish e he hh,(h e he).2 hh,sub_zero]
    · have same (k : Fin r) : X e (Function.update c v k) = X e c := by
        apply (h e he).1
        intro w hw
        have hn : w ≠ v := fun h' => u (h' ▸ (mem_inter.mp hw).1)
        exact Function.update_of_ne hn _ _
      simp only [Y,same,con,sub_self]

/-- Fourth moment of a sum of arbitrary real observables of at most d coordinates. -/
private theorem tensor (H : Finset (Finset V)) (T : Finset V) (d : ℕ)
    (X : Finset V → (V → Fin r) → ℝ) (h : localSum H T d X) :
    m4 (fun c => ∑ e ∈ H, X e c) ≤ (16*(r:ℝ))^d * m2 (fun c => ∑ e ∈ H, X e c)^2 := by
  induction T using Finset.induction_on generalizing d X with
  | empty => exact flat H ∅ d X h (.inl rfl)
  | @insert v S hv ih =>
    cases d with
    | zero => exact flat H _ 0 X h (.inr rfl)
    | succ d =>
      let Y := fun e c => av fun j => X e (Function.update c v j)
      let Z := fun j e c => X e (Function.update c v j) - Y e c
      let F := fun c => ∑ e ∈ H, X e c
      let A := fun c => ∑ e ∈ H, Y e c
      let B := fun j c => ∑ e ∈ H, Z j e c
      obtain ⟨hy,hz⟩ := pieces H S v hv d X h
      have eq (c) (j) : A c + B j c = F (Function.update c v j) := by
        simp only [A,B,F,Z,sum_sub_distrib,add_sub_cancel]
      have hB (c) : (av fun j => B j c) = 0 := by
        unfold B
        rw [avsum H (fun e j => Z j e c)]
        exact sum_eq_zero fun e _ => by simp only [Z,sub,con,Y,sub_self]
      have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
      have hk : 16 * (16*(r:ℝ))^d ≤ (16*(r:ℝ))^(d+1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hj : 3 * (16*(r:ℝ))^d * Fintype.card (Fin r) ≤ (16*(r:ℝ))^(d+1) := by
        rw [Fintype.card_fin,pow_succ]
        nlinarith only [show 0 ≤ (16*(r:ℝ))^d * r by positivity]
      have t := combine A B hB _ _ (by positivity) hk hj (ih _ Y hy) (fun j => ih _ (Z j) (hz j))
      simp only [eq] at t
      rw [resample v (fun c => F c ^ 4),resample v (fun c => F c ^ 2)] at t
      exact t

private theorem minor (x s : ℝ) (hs : 0 ≤ s) :
    s^2*x^2 - x^4 + 2*s^3*x ≤ 2*s^4*(if 0 ≤ x then 1 else 0) := by
  split
  · nlinarith only [sq_nonneg (s^2-s*x),sq_nonneg (s^2-x^2)]
  · rename_i h
    have hx : x < 0 := lt_of_not_ge h
    have hn := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs 3) hx.le
    rcases le_total x (-s) with u|u
    · have hq : s^2 ≤ x^2 := by nlinarith
      nlinarith only [hn,mul_le_mul_of_nonneg_right hq (sq_nonneg x)]
    · have hq : x^2 ≤ -(s*x) := by nlinarith
      nlinarith only [hn,mul_le_mul_of_nonneg_left hq (sq_nonneg s),sq_nonneg (x^2)]

private theorem tailBound [Nonempty I] (f : I → ℝ) (L : ℝ) (hl : 1 ≤ L)
    (h : av f = 0) (h4 : m4 f ≤ L * m2 f ^ 2) :
    (Fintype.card I : ℝ) ≤ (#{i | 0 ≤ f i} : ℝ) * (8*L) := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  rcases (pos2 f).eq_or_lt with hz|hp
  · have eq : (∑ i, f i ^ 2) = 0 := by
      exact (div_eq_zero_iff.mp (show (∑ i, f i ^ 2) / Fintype.card I = 0 from hz.symm)).resolve_right hn.ne'
    have hz' (i) : f i = 0 := by
      have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp eq i (mem_univ i)
      simpa using hh
    simp only [hz',le_refl,filter_true,card_univ]
    exact le_mul_of_one_le_right hn.le (by linarith)
  have hl' : 0 < L := by linarith
  let s := Real.sqrt (2*L*m2 f)
  let p := av (fun i => if 0 ≤ f i then (1:ℝ) else 0)
  have hs : s^2 = 2*L*m2 f := Real.sq_sqrt (by positivity)
  have hs' : s^4 = (2*L*m2 f)^2 := by rw [← hs,← pow_mul]
  have hw := mono (fun i => minor (f i) s (Real.sqrt_nonneg _))
  rw [add,sub,mul (s^2),mul (2*s^3),h,mul (2*s^4)] at hw
  change s^2*m2 f - m4 f + 2*s^3*0 ≤ 2*s^4*p at hw
  rw [hs,hs'] at hw
  have h1 : 1 ≤ p * (8*L) := by
    apply le_of_mul_le_mul_left _ (show 0 < L * m2 f ^ 2 by positivity)
    linarith only [hw,h4]
  simp only [p,av,sum_boole] at h1
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,one_mul] at h1
  exact h1
private theorem average (e : Finset V) (he : e.card = r) :
    (∑ c : V → Fin r, if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ)^r) := by
  let a := Fintype.equivFinOfCardEq (α := ↥e) (by simpa using he)
  let Y := {v : V // v ∉ e} → Fin r
  let E : (V → Fin r) ≃ (Fin r → Fin r) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ e) (fun _ => Fin r)).trans
      (Equiv.prodCongr (Equiv.arrowCongr a (Equiv.refl _)) (Equiv.refl _))
  have ok (c : V → Fin r) :
      (∀ j, ∃ v ∈ e, c v = j) ↔ Function.Bijective (E c).1 := by
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      obtain ⟨v,hv,eq⟩ := h j
      refine ⟨a ⟨v,hv⟩,?_⟩
      change c (a.symm (a ⟨v,hv⟩)).val = j
      rwa [a.symm_apply_apply]
    · intro h j
      obtain ⟨t,ht⟩ := h j
      exact ⟨_,(a.symm t).property,ht⟩
  let B := {f : Fin r → Fin r // Function.Bijective f}
  let D : B ≃ Equiv.Perm (Fin r) := {
    toFun := fun f => Equiv.ofBijective f.val f.property
    invFun := fun f => ⟨f,f.bijective⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  have n : #{f : Fin r → Fin r | Function.Bijective f} = r.factorial := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr D
  have sm := Fintype.sum_equiv E
    (fun c => if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0)
    (fun t => if Function.Bijective t.1 then (1:ℝ) else 0)
    (fun c => by simp only [ok c])
  rw [sm,Fintype.sum_prod_type, Fintype.card_congr E,Fintype.card_prod,sum_comm]
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_boole,n,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hr := NeZero.ne r
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  field_simp

theorem density : OMA.R_opg_simultaneous_partition_of_hypergraphs_R2.H1 := by
  intro r hr
  let : NeZero r := ⟨by omega⟩
  let L := (16*(r:ℝ))^r
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hl : 1 ≤ L := one_le_pow₀ (by linarith)
  refine ⟨Real.sqrt (8*L),Real.sqrt_nonneg _,?_⟩
  intro V _ _ H h
  let p := (r.factorial : ℝ) / (r:ℝ)^r
  let X := fun (e : Finset V) (c : V → Fin r) =>
    (if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0) - p
  let f := fun c => ∑ e ∈ H, X e c
  have loc : localSum H univ r X := by
    intro e he
    rw [inter_univ,h e he]
    refine ⟨?_,fun u => (lt_irrefl _ u).elim⟩
    intro c b u
    have eq : (∀ j, ∃ v ∈ e, c v = j) ↔ (∀ j, ∃ v ∈ e, b v = j) := by
      constructor
      · intro w j
        obtain ⟨v,hv,hj⟩ := w j
        exact ⟨v,hv,(u v hv).symm.trans hj⟩
      · intro w j
        obtain ⟨v,hv,hj⟩ := w j
        exact ⟨v,hv,(u v hv).trans hj⟩
    simp only [X,eq]
  have z : av f = 0 := by
    unfold f
    rw [avsum]
    refine sum_eq_zero fun e he => ?_
    have hn : (Fintype.card (V → Fin r) : ℝ) ≠ 0 := by positivity
    unfold X
    rw [sub,con,av,average e (h e he)]
    change _ * p / _ - p = 0
    field_simp
    ring
  have eq (c) : f c = (numMeetingAll c H : ℝ) - (r.factorial : ℝ) * H.card / (r:ℝ)^r := by
    simp only [f,X,numMeetingAll,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole,p]
    ring
  have u := tailBound f L hl z (tensor H univ r X loc)
  simp only [eq,sub_nonneg] at u
  rw [Real.sq_sqrt (by linarith : 0 ≤ 8*L)]
  exact u
end
end RainbowDensity

theorem OMA.solution : OMA.R_opg_simultaneous_partition_of_hypergraphs_R2.H1 :=
  RainbowDensity.density
