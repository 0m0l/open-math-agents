import OMAReductions.R_oeis_a275972_R1

namespace Dec02A275972
open scoped BigOperators
noncomputable section
abbrev PS := PowerSeries ℤ
abbrev PP := Polynomial ℤ
private def g (w : ℕ) : PS := PowerSeries.mk fun n => if 0 < n ∧ n % w = 0 then 1 else 0

private theorem factor (w : ℕ) (hw : 0 < w) :
    g w * (1 - PowerSeries.X ^ w) = PowerSeries.X ^ w := by
  ext n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_X_pow]
  simp only [g,PowerSeries.coeff_mk]
  by_cases hn : w ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+w := ⟨n-w,by omega⟩
    by_cases hk : k=0
    · subst k
      simp [hw]
    · have hkw : k+w ≠ w := by omega
      have hkpos : 0 < k := by omega
      have hp : 0 < k+w := by omega
      simp [hp, hkpos, Nat.add_mod k w w, hk]
  · have hn' : n < w := by omega
    simp [hn, Nat.mod_eq_of_lt hn', show n ≠ w by omega]
    omega

private def p (L w : ℕ) : PP :=
  Polynomial.X ^ w * ∑ i ∈ Finset.range (L/w), (Polynomial.X ^ w)^i

private theorem period (L w : ℕ) (hw : 0 < w) (hd : w ∣ L) :
    g w * (1 - PowerSeries.X ^ L) = (p L w : PS) := by
  have hwL : w*(L/w)=L := Nat.mul_div_cancel' hd
  have hgeom := geom_sum_mul_neg (PowerSeries.X ^ w : PS) (L/w)
  rw [← pow_mul, hwL] at hgeom
  rw [← hgeom]
  have he := factor w hw
  rw [show g w * ((∑ i ∈ Finset.range (L/w), (PowerSeries.X ^ w : PS)^i) *
      (1-PowerSeries.X^w)) = (g w * (1-PowerSeries.X^w)) *
      ∑ i ∈ Finset.range (L/w), (PowerSeries.X ^ w : PS)^i by ring, he]
  change _ = Polynomial.coeToPowerSeries.ringHom (p L w)
  rw [p, map_mul, map_pow, map_sum]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

private theorem degree (L w : ℕ) (hw : 0 < w) (hd : w ∣ L) : (p L w).natDegree ≤ L := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold p
  rw [Finset.mul_sum]
  change Polynomial.lcoeff ℤ n (∑ i ∈ Finset.range (L/w), Polynomial.X ^ w * (Polynomial.X ^ w)^i) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change (Polynomial.X ^ w * (Polynomial.X ^ w)^i : PP).coeff n = 0
  rw [← pow_mul, ← pow_add, Polynomial.coeff_X_pow]
  have hh : w + w * i ≤ L := by
    have H := Nat.mul_le_mul_left w (show 1+i ≤ L/w by omega)
    rwa [Nat.mul_add,Nat.mul_one,Nat.mul_div_cancel' hd] at H
  simp [show n ≠ w + w*i by omega]

private def gprod : List ℕ → PS
  | [] => 1
  | w::ws => g w * gprod ws
private def pprod (L : ℕ) : List ℕ → PP
  | [] => 1
  | w::ws => p L w * pprod L ws

private theorem period_prod (L : ℕ) (ws : List ℕ)
    (h : ∀ w ∈ ws, 0<w ∧ w∣L) :
    gprod ws * (1-PowerSeries.X^L)^ws.length = (pprod L ws : PS) := by
  induction ws with
  | nil => simp [gprod,pprod]
  | cons w ws ih =>
    obtain ⟨hw,hd⟩ := h w (by simp)
    simp only [gprod, pprod, List.length_cons, pow_succ]
    rw [show g w * gprod ws * ((1-PowerSeries.X^L)^ws.length * (1-PowerSeries.X^L)) =
      (g w * (1-PowerSeries.X^L)) * (gprod ws * (1-PowerSeries.X^L)^ws.length) by ring,
      period L w hw hd, ih (fun q hq => h q (by simp [hq]))]
    exact (Polynomial.coeToPowerSeries.ringHom.map_mul _ _).symm

private theorem degree_prod (L : ℕ) (ws : List ℕ)
    (h : ∀ w ∈ ws, 0<w ∧ w∣L) : (pprod L ws).natDegree ≤ L * ws.length := by
  induction ws with
  | nil => simp [pprod]
  | cons w ws ih =>
    obtain ⟨hw,hd⟩ := h w (by simp)
    have he := Polynomial.natDegree_mul_le_of_le (degree L w hw hd) (ih (fun q hq => h q (by simp [hq])))
    simpa [pprod,List.length_cons,Nat.mul_succ,Nat.add_comm] using he

private theorem p_normal (L : ℕ) (ws : List ℕ) (n k : ℕ)
    (h : ∀ w ∈ ws, 0<w ∧ w∣L) (hk : ws.length ≤ k) (hn : k*L < n) :
    PowerSeries.coeff n (gprod ws * (1-PowerSeries.X^L)^k) = 0 := by
  have e : k = ws.length +(k-ws.length) := by omega
  conv_lhs => rhs; rw [e, pow_add, ← mul_assoc, period_prod L ws h]
  let q : PP := pprod L ws * (1 - Polynomial.X^L)^(k-ws.length)
  change PowerSeries.coeff n (Polynomial.coeToPowerSeries.ringHom (pprod L ws) *
    (1-PowerSeries.X^L)^(k-ws.length)) = 0
  have hcoe : (q : PS) = Polynomial.coeToPowerSeries.ringHom (pprod L ws) *
    (1-PowerSeries.X^L)^(k-ws.length) := by
    change Polynomial.coeToPowerSeries.ringHom (pprod L ws * (1-Polynomial.X^L)^(k-ws.length)) = _
    simp
  rw [← hcoe,Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hb : (1 - (Polynomial.X:PP)^L).natDegree ≤ L :=
    Polynomial.natDegree_sub_le_of_le
      (p := (1:PP)) (q := Polynomial.X ^ L)
      (by rw [Polynomial.natDegree_one])
      (Polynomial.natDegree_pow_le_of_le L Polynomial.natDegree_X_le |>.trans_eq (Nat.mul_one L))
  have hq := Polynomial.natDegree_mul_le_of_le (degree_prod L ws h)
    (Polynomial.natDegree_pow_le_of_le (k-ws.length) hb)
  have he : L * ws.length + (k-ws.length) * L = k*L := by
    calc
      _ = (ws.length+(k-ws.length))*L := by rw [Nat.add_mul, Nat.mul_comm ws.length L]
      _ = _ := by rw [← e]
  exact (hq.trans_eq he).trans_lt hn

private def terms : List (ℤ × List ℕ) :=
  [(1,[4,3,2,1]),(-1,[6,3,1]),(-1,[6,5,3]),(-1,[5,3,2]),(-1,[5,4,2]),
   (-1,[6,4,2]),(-1,[4,4,2]),(1,[7,3]),(1,[7,4]),(1,[8,4]),(1,[6,4]),
   (1,[8,6]),(1,[8,2]),(-1,[10])]

private def series (ts : List (ℤ × List ℕ)) : PS :=
  (ts.map fun t => PowerSeries.C t.1 * gprod t.2).sum

private theorem degree_series (ts : List (ℤ × List ℕ))
    (h : ∀ t ∈ ts, t.2.length ≤ 4 ∧ ∀ w ∈ t.2, 0<w ∧ w∣840) (n : ℕ) (hn : 3360<n) :
    PowerSeries.coeff n (series ts * (1-PowerSeries.X^840)^4) = 0 := by
  induction ts with
  | nil => simp [series]
  | cons t ts ih =>
    obtain ⟨hl,hw⟩ := h t (by simp)
    simp only [series,List.map_cons,List.sum_cons,add_mul,map_add, mul_assoc,PowerSeries.coeff_C_mul]
    rw [p_normal 840 t.2 n 4 hw hl (by omega),mul_zero,zero_add]
    exact ih (fun t ht => h t (by simp [ht]))

private def a (n : ℕ) : ℤ := PowerSeries.coeff n (series terms)

private theorem recurrence (n : ℕ) (hn : 0<n) :
    a (n+3360) - 4*a (n+2520) + 6*a (n+1680) - 4*a (n+840) + a n = 0 := by
  have hterms : ∀ t ∈ terms, t.2.length ≤ 4 ∧ ∀ w ∈ t.2, 0<w ∧ w∣840 := by
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have H := degree_series terms hterms (n+3360) (by omega)
  have he : (1-(PowerSeries.X:PS)^840)^4 =
      1 - PowerSeries.C 4 * PowerSeries.X^840 + PowerSeries.C 6 * PowerSeries.X^1680 -
      PowerSeries.C 4 * PowerSeries.X^2520 + PowerSeries.X^3360 := by
    norm_num only [map_ofNat]
    ring
  rw [he] at H
  simp only [mul_add,mul_sub,mul_one,map_add,map_sub,←mul_assoc,PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_C,ite_cond_eq_true, show 840 ≤ n+3360 by omega,
    show 1680 ≤ n+3360 by omega, show 2520 ≤ n+3360 by omega, show 3360 ≤ n+3360 by omega,
    if_true, show n+3360-840 = n+2520 by omega, show n+3360-1680 = n+1680 by omega,
    show n+3360-2520 = n+840 by omega, show n+3360-3360 = n by omega] at H
  unfold a
  linarith

private def admissible (w : ℕ) (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ p.1 % w = 0
private instance (w : ℕ) (p : ℕ × ℕ) : Decidable (admissible w p) := inferInstanceAs (Decidable (_ ∧ _))

private def index (w n : ℕ) := (Finset.HasAntidiagonal.antidiagonal n).filter (admissible w)

private def connect (w : ℕ) (s : (ℕ × ℕ) × List ℕ) : List ℕ := s.1.1/w :: s.2

private def bag : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n=0 then {[]} else ∅
  | w::ws, n => ((index w n).sigma fun p => bag ws p.2).image fun t => connect w (t.1,t.2)

private def fits : List ℕ → List ℕ → ℕ → Prop
  | [], [], n => n = 0
  | w::ws, x::xs, n => 0<x ∧ w*x≤n ∧ fits ws xs (n-w*x)
  | _, _, _ => False

private theorem fits_mem (ws : List ℕ) (h : ∀ w ∈ ws, 0<w) (n : ℕ) (xs : List ℕ) :
    xs ∈ bag ws n ↔ fits ws xs n := by
  induction ws generalizing n xs with
  | nil => cases xs <;> by_cases he : n=0 <;> simp [bag,fits,he]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hw' : ∀ w' ∈ ws, 0<w' := fun w' hw' => h w' (by simp [hw'])
    constructor
    · intro hm
      simp only [bag,Finset.mem_image,Finset.mem_sigma,index,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,admissible] at hm
      obtain ⟨⟨⟨m,k⟩,ys⟩,⟨⟨hadd,hm,hmod⟩,hys⟩,rfl⟩ := hm
      have hd : w ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have eq := Nat.mul_div_cancel' hd
      have hpos : 0 < m/w := Nat.div_pos (Nat.le_of_dvd hm hd) hw
      simp only [connect,fits]
      rw [eq,show n-m=k by simpa using (show m+k=n → n-m=k by omega) hadd]
      exact ⟨hpos,by simpa using (show m+k=n → m≤n by omega) hadd,(ih hw' k ys).mp hys⟩
    · intro hf
      cases xs with
      | nil => exact False.elim hf
      | cons x xs =>
        obtain ⟨hx,hwxn,hrest⟩ := hf
        rw [bag, Finset.mem_image]
        refine ⟨⟨(w*x,n-w*x),xs⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma,index,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,admissible]
          exact ⟨⟨by omega,Nat.mul_pos hw hx,by simp⟩,(ih hw' _ _).mpr hrest⟩
        · simp [connect,Nat.mul_div_cancel_left _ hw]

private theorem card_bag (ws : List ℕ) (h : ∀ w∈ws,0<w) (n : ℕ) :
    (bag ws n).card = PowerSeries.coeff n (gprod ws) := by
  induction ws generalizing n with
  | nil => by_cases hn : n=0 <;> simp [bag,gprod,PowerSeries.coeff_one,hn]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hws : ∀ w'∈ws,0<w' := fun w' hw' => h w' (by simp [hw'])
    rw [bag,Finset.card_image_of_injOn,Finset.card_sigma,Nat.cast_sum,gprod,PowerSeries.coeff_mul]
    · simp only [ih hws,g,PowerSeries.coeff_mk,index,Finset.sum_filter,admissible]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hp' : 0 < p.1 ∧ p.1 % w = 0 <;> simp [hp']
    · intro ⟨⟨a,b⟩,xs⟩ h1 ⟨⟨c,d⟩,ys⟩ h2 he
      simp only [connect,List.cons.injEq] at he
      obtain ⟨hfirst,rfl⟩ := he
      change (⟨(a,b),xs⟩ : Σ _ : ℕ×ℕ, List ℕ) ∈ (index w n).sigma (fun p => bag ws p.2) at h1
      change (⟨(c,d),xs⟩ : Σ _ : ℕ×ℕ, List ℕ) ∈ (index w n).sigma (fun p => bag ws p.2) at h2
      simp only [Finset.mem_sigma,index,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,admissible] at h1 h2
      have ha := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1.1.2.2 : w ∣ a)
      have hc := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2.1.2.2 : w ∣ c)
      have hac : a=c := by rw [← ha, ← hc, hfirst]
      have hbd : b=d := by have H := h1.1.1; have H' := h2.1.1; omega
      subst c; subst d; rfl

abbrev Quad := ℕ × ℕ × ℕ × ℕ
private def dom (n : ℕ) (q : Quad) : Prop :=
  let (a,b,c,d) := q
  0<a ∧ a<b ∧ b<c ∧ c<d ∧ a+b+c+d=n
private instance (n : ℕ) (q : Quad) : Decidable (dom n q) := by
  rcases q with ⟨a,b,c,d⟩
  unfold dom
  infer_instance
private def quads (n : ℕ) : Finset Quad :=
  let r := Finset.range (n+1)
  (r ×ˢ (r ×ˢ (r ×ˢ r))).filter (dom n)
private theorem mem_quads (n a b c d : ℕ) : (a,b,c,d) ∈ quads n ↔
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ a+b+c+d=n := by
  simp only [quads,Finset.mem_filter,Finset.mem_product,Finset.mem_range,dom]
  omega
private def sub (n : ℕ) (p : Quad → Prop) [DecidablePred p] : Finset Quad := (quads n).filter p
private theorem shape0 (n : ℕ) : (sub n (fun (a,b,c,d) => True)).card = (bag [4, 3, 2, 1] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a,c-b,d-c])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨t,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,x+y+z,x+y+z+t),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape1 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=c)).card = (bag [6, 3, 1] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a,d-c])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,2*x+y,2*x+y+z),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape2 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=d)).card = (bag [6, 5, 3] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [c-b,d-c,b-a])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x+y,x+y+z,2*x+y+z,2*x+2*y+z),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape3 (n : ℕ) : (sub n (fun (a,b,c,d) => a+c=d)).card = (bag [5, 3, 2] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a,c-b])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,x+y+z,2*x+y+z),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape4 (n : ℕ) : (sub n (fun (a,b,c,d) => b+c=d)).card = (bag [5, 4, 2] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a,c-b])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,x+y+z,2*x+2*y+z),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape5 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b+c=d)).card = (bag [6, 4, 2] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a,c-b])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,x+y+z,3*x+2*y+z),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape6 (n : ℕ) : (sub n (fun (a,b,c,d) => a+d=b+c)).card = (bag [4, 4, 2] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a,c-b])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨z,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,x+y+z,x+2*y+z),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape7 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=c ∧ a+c=d)).card = (bag [7, 3] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,2*x+y,3*x+y),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape8 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=c ∧ b+c=d)).card = (bag [7, 4] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,2*x+y,3*x+2*y),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape9 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=c ∧ a+b+c=d)).card = (bag [8, 4] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,2*x+y,4*x+2*y),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape10 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=c ∧ a+d=b+c)).card = (bag [6, 4] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,b-a])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,x+y,2*x+y,2*x+2*y),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape11 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=d ∧ a+d=b+c)).card = (bag [8, 6] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [b-a,c-b])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x+y,2*x+y,2*x+2*y,3*x+2*y),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape12 (n : ℕ) : (sub n (fun (a,b,c,d) => a+c=d ∧ a+d=b+c)).card = (bag [8, 2] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a,c-b])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨y,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,2*x,2*x+y,3*x+y),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private theorem shape13 (n : ℕ) : (sub n (fun (a,b,c,d) => a+b=c ∧ a+c=d ∧ a+d=b+c)).card = (bag [10] n).card := by
  apply Finset.card_bij (fun (a,b,c,d) _ => [a])
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_filter,mem_quads] at h
    rw [fits_mem _ (by decide +kernel)]
    simp only [fits]
    omega
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [sub,Finset.mem_filter,mem_quads] at h h'
    simp only [List.cons.injEq,Prod.mk.injEq] at e ⊢
    omega
  · intro l hl
    rw [fits_mem _ (by decide +kernel)] at hl
    rcases l with _ | ⟨x,l⟩
    · simp [fits] at hl
    rcases l with _ | ⟨v,l⟩
    · refine ⟨(x,2*x,3*x,4*x),?_ ,?_⟩
      · rw [sub,Finset.mem_filter,mem_quads]
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
      · simp
        try simp only [fits] at hl
        try simp only [and_true]
        try omega
    · simp [fits] at hl
private def clean (q : Quad) : Prop := let (a,b,c,d) := q
  a+b≠c ∧ a+b≠d ∧ a+c≠d ∧ b+c≠d ∧ a+b+c≠d ∧ a+d≠b+c
private instance (q : Quad) : Decidable (clean q) := by rcases q with ⟨a,b,c,d⟩; unfold clean; infer_instance
private def chi (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private theorem chi_split (a b c d : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    chi (clean (a,b,c,d)) =
      1 - chi (a+b=c) - chi (a+b=d) - chi (a+c=d) - chi (b+c=d) - chi (a+b+c=d) - chi (a+d=b+c)
      + chi (a+b=c ∧ a+c=d) + chi (a+b=c ∧ b+c=d) + chi (a+b=c ∧ a+b+c=d) + chi (a+b=c ∧ a+d=b+c)
      + chi (a+b=d ∧ a+d=b+c) + chi (a+c=d ∧ a+d=b+c) - chi (a+b=c ∧ a+c=d ∧ a+d=b+c) := by
  by_cases hA : a+b=c <;> by_cases hB : a+b=d <;> by_cases hC : a+c=d <;> by_cases hD : b+c=d <;>
    by_cases hE : a+b+c=d <;> by_cases hF : a+d=b+c <;>
    first | omega | (simp only [clean,chi,hA,hB,hC,hD,hE,hF,not_true_eq_false,not_false_eq_true,true_and,false_and,and_true,and_false,if_true,if_false] <;> split_ifs <;> omega)

private theorem sub_sum (n : ℕ) (p : Quad → Prop) [DecidablePred p] :
    ((sub n p).card : ℤ) = ∑ q ∈ quads n, chi (p q) := by
  rw [sub, Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  simp [chi]

private theorem a_expanded (n : ℕ) : a n =
    (bag [4,3,2,1] n).card - (bag [6,3,1] n).card - (bag [6,5,3] n).card - (bag [5,3,2] n).card
    - (bag [5,4,2] n).card - (bag [6,4,2] n).card - (bag [4,4,2] n).card + (bag [7,3] n).card
    + (bag [7,4] n).card + (bag [8,4] n).card + (bag [6,4] n).card + (bag [8,6] n).card
    + (bag [8,2] n).card - (bag [10] n).card := by
  unfold a series terms
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,map_add,map_zero,PowerSeries.coeff_C_mul]
  rw [card_bag [4,3,2,1] (by decide +kernel),card_bag [6,3,1] (by decide +kernel),
    card_bag [6,5,3] (by decide +kernel),card_bag [5,3,2] (by decide +kernel),
    card_bag [5,4,2] (by decide +kernel),card_bag [6,4,2] (by decide +kernel),
    card_bag [4,4,2] (by decide +kernel),card_bag [7,3] (by decide +kernel),
    card_bag [7,4] (by decide +kernel),card_bag [8,4] (by decide +kernel),
    card_bag [6,4] (by decide +kernel),card_bag [8,6] (by decide +kernel),
    card_bag [8,2] (by decide +kernel),card_bag [10] (by decide +kernel)]
  ring

private theorem inclusive_count (n : ℕ) : ((sub n clean).card : ℤ) = a n := by
  rw [a_expanded, ← shape0, ← shape1, ← shape2, ← shape3, ← shape4, ← shape5, ← shape6,
    ← shape7, ← shape8, ← shape9, ← shape10, ← shape11, ← shape12, ← shape13]
  simp only [sub_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b,c,d⟩ h
  have ⟨ha,hab,hbc,hcd,_⟩ := (mem_quads n a b c d).mp h
  simpa [chi] using chi_split a b c d ha hab hbc hcd

private def good (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

private theorem elemSum (a b c d : ℕ) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (A : Finset ℕ) (hA : A ⊆ {a,b,c,d}) : A.sum id =
      (if a∈A then a else 0)+(if b∈A then b else 0)+(if c∈A then c else 0)+(if d∈A then d else 0) := by
  have ha : ({a,b,c,d} : Finset ℕ).filter (· ∈ A) = A := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hA hx
  conv_lhs => rw [← ha, Finset.sum_filter]
  simp only [id_eq, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, show a≠b by omega, show a≠c by omega, show a≠d by omega,
    show b≠c by omega, show b≠d by omega, show c≠d by omega, false_or, or_false, not_false_eq_true, Finset.sum_singleton]
  ac_rfl

set_option maxHeartbeats 1300000 in
private theorem sufficient (a b c d : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (h1 : a+b ≠ c) (h2 : a+b ≠ d) (h3 : a+c ≠ d) (h4 : b+c ≠ d) (h5 : a+b+c ≠ d)
    (h6 : a+d ≠ b+c) : good {a,b,c,d} := by
  intro A hA B hB hs
  rw [Finset.mem_powerset] at hA hB
  have haS := elemSum a b c d hab hbc hcd A hA
  have hbS := elemSum a b c d hab hbc hcd B hB
  rw [haS,hbS] at hs
  have ext' (ha' : a∈A ↔ a∈B) (hb' : b∈A ↔ b∈B) (hc' : c∈A ↔ c∈B) (hd' : d∈A ↔ d∈B) : A=B := by
    ext x
    by_cases h : x ∈ ({a,b,c,d}:Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> assumption
    · exact ⟨fun hx => (h (hA hx)).elim, fun hx => (h (hB hx)).elim⟩
  split_ifs at hs with aA bA cA dA aB bB cB dB <;> first | omega | exact ext' (by simp_all) (by simp_all) (by simp_all) (by simp_all)

private theorem necessary (a b c d : ℕ) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (H : good {a,b,c,d}) : a+b≠c ∧ a+b≠d ∧ a+c≠d ∧ b+c≠d ∧ a+b+c≠d ∧ a+d≠b+c := by
  have hai : a≠b := by omega
  have hci : a≠c := by omega
  have hdi : a≠d := by omega
  have hbc' : b≠c := by omega
  have hbad (A B : Finset ℕ) (hA : A ⊆ {a,b,c,d}) (hB : B ⊆ {a,b,c,d})
      (haA : a∈A) (haB : a∉B) : A.sum id ≠ B.sum id := by
    intro h
    apply haB
    rwa [← H A (Finset.mem_powerset.mpr hA) B (Finset.mem_powerset.mpr hB) h]
  have badB (A B : Finset ℕ) (hA : A ⊆ {a,b,c,d}) (hB : B ⊆ {a,b,c,d})
      (hBA : b∈A) (hBB : b∉B) : A.sum id ≠ B.sum id := by
    intro h
    apply hBB
    rwa [← H A (Finset.mem_powerset.mpr hA) B (Finset.mem_powerset.mpr hB) h]
  have sub_pair (x y : ℕ) (hx : x∈({a,b,c,d}:Finset ℕ)) (hy : y∈({a,b,c,d}:Finset ℕ)) :
      ({x,y}:Finset ℕ) ⊆ {a,b,c,d} := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [Finset.sum_insert,hai] using hbad {a,b} {c} (sub_pair _ _ (by simp) (by simp)) (by simp) (by simp) (by simp [hci])
  · simpa [Finset.sum_insert,hai] using hbad {a,b} {d} (sub_pair _ _ (by simp) (by simp)) (by simp) (by simp) (by simp [hdi])
  · simpa [Finset.sum_insert,hci] using hbad {a,c} {d} (sub_pair _ _ (by simp) (by simp)) (by simp) (by simp) (by simp [hdi])
  · simpa [Finset.sum_insert,hbc'] using badB {b,c} {d} (sub_pair _ _ (by simp) (by simp)) (by simp) (by simp) (by simp [show b≠d by omega])
  · simpa [Finset.sum_insert,hai,hci,hbc',Nat.add_assoc] using hbad {a,b,c} {d} (by simp) (by simp) (by simp) (by simp [hdi])
  · simpa [Finset.sum_insert,hdi,hbc'] using hbad {a,d} {b,c} (sub_pair _ _ (by simp) (by simp)) (sub_pair _ _ (by simp) (by simp)) (by simp) (by simp [hai,hci])

private def liftQ (q : Quad) : Finset ℕ := let (a,b,c,d) := q; {a,b,c,d}
private noncomputable def target (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (((Finset.Icc 1 n).powerset.filter (fun s => s.sum id=n ∧ good s)).filter (fun s => s.card=4))

private theorem tuple_inj (a b c d a' b' c' d' : ℕ)
    (hab : a<b) (hbc : b<c) (hcd : c<d) (ha'b' : a'<b') (hb'c' : b'<c') (hc'd' : c'<d')
    (eq : ({a,b,c,d} : Finset ℕ) = {a',b',c',d'}) : (a,b,c,d)=(a',b',c',d') := by
  have ha : a ∈ ({a',b',c',d'}:Finset ℕ) := by rw [← eq]; simp
  have ha' : a' ∈ ({a,b,c,d}:Finset ℕ) := by rw [eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha ha'
  have he : a=a' := by omega
  subst a'
  have hb : b ∈ ({a,b',c',d'}:Finset ℕ) := by rw [← eq]; simp
  have hb' : b' ∈ ({a,b,c,d}:Finset ℕ) := by rw [eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb hb'
  have he : b=b' := by omega
  subst b'
  have hc : c ∈ ({a,b,c',d'}:Finset ℕ) := by rw [← eq]; simp
  have hc' : c' ∈ ({a,b,c,d}:Finset ℕ) := by rw [eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc hc'
  have he : c=c' := by omega
  subst c'
  have hd : d ∈ ({a,b,c,d'}:Finset ℕ) := by rw [← eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  have he : d=d' := by omega
  subst d'
  rfl

private theorem cast_target (n : ℕ) : (sub n clean).card = (target n).card := by
  classical
  apply Finset.card_nbij liftQ
  · rintro ⟨a,b,c,d⟩ h
    rw [sub,Finset.mem_coe, Finset.mem_filter,mem_quads] at h
    obtain ⟨⟨ha,hab,hbc,hcd,hs⟩,h⟩ := h
    change clean (a,b,c,d) at h
    unfold clean at h
    simp only [liftQ,target,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset]
    have hb : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by omega
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb
    refine ⟨⟨?_,?_,sufficient a b c d ha hab hbc hcd h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩,?_⟩
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      omega
    · simpa [Finset.sum_insert,h1,h2,h3,h4,h5,h6,Nat.add_assoc] using hs
    · simp [Finset.card_insert_of_notMem,h1,h2,h3,h4,h5,h6]
  · rintro ⟨a,b,c,d⟩ h ⟨a',b',c',d'⟩ h' e
    rw [Finset.mem_coe,sub,Finset.mem_filter,mem_quads] at h h'
    exact tuple_inj a b c d a' b' c' d' h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h'.1.2.1 h'.1.2.2.1 h'.1.2.2.2.1 e
  · intro s hs
    simp only [target,Finset.mem_coe,Finset.mem_filter,Finset.mem_powerset] at hs
    obtain ⟨⟨hsub,hsum,hgood⟩,hcard⟩ := hs
    let v := s.orderEmbOfFin hcard
    let q : Quad := (v 0,v 1,v 2,v 3)
    have hset : liftQ q = s := by
      rw [← s.image_orderEmbOfFin_univ hcard]
      ext x
      simp only [liftQ,q,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro (rfl|rfl|rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp [v]
    refine ⟨q,?_ ,hset⟩
    have h01 : v 0<v 1 := v.strictMono (by decide)
    have h12 : v 1<v 2 := v.strictMono (by decide)
    have h23 : v 2<v 3 := v.strictMono (by decide)
    have hpos : 0<v 0 := (Finset.mem_Icc.mp (hsub (s.orderEmbOfFin_mem hcard 0))).1
    simp only [Finset.mem_coe,sub,Finset.mem_filter,q,mem_quads]
    refine ⟨⟨hpos,h01,h12,h23,?_⟩,?_⟩
    · rw [← hset] at hsum
      simpa [liftQ,q,Finset.sum_insert,Nat.add_assoc,
        show v 0≠v 1 by omega,show v 0≠v 2 by omega,show v 0≠v 3 by omega,
        show v 1≠v 2 by omega,show v 1≠v 3 by omega,show v 2≠v 3 by omega] using hsum
    · rw [← hset] at hgood
      exact necessary _ _ _ _ h01 h12 h23 hgood

private theorem step_coeff (w : ℕ) (hw : 0<w) (F : PS) (n : ℕ) :
    PowerSeries.coeff n (g w * F) =
      if w≤n then PowerSeries.coeff (n-w) (g w * F) + PowerSeries.coeff (n-w) F else 0 := by
  have hf : (g w * F) * (1-PowerSeries.X^w) = F * PowerSeries.X^w := by
    linear_combination F * (factor w hw)
  have he := congr_arg (PowerSeries.coeff n) hf
  simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow'] at he
  split_ifs at he ⊢ with h <;> omega

private def roll : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _::_, [] => []
  | x::xs, y::ys => y :: roll xs (ys ++ [y+x])

private theorem roll_ok (f o : ℕ → ℤ) (w : ℕ) (hw : 0<w)
    (hr : ∀ i, o (i+w) = o i + f i) (k l : ℕ) :
    roll ((List.range' k l).map f) ((List.range' k w).map o) = (List.range' k l).map o := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    obtain ⟨v,rfl⟩ : ∃ v, w=v+1 := ⟨w-1,by omega⟩
    simp only [List.range'_succ,List.map_cons,roll,List.cons.injEq,true_and]
    rw [← hr]
    have he : (List.range' (k+1) v).map o ++ [o (k+(v+1))] = (List.range' (k+1) (v+1)).map o := by
      have H := List.range'_append_1 (s:=k+1) (m:=v) (n:=1)
      have H' := congr_arg (List.map o) H
      simpa only [List.map_append,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        show k+(v+1)=k+1+v by omega] using H'
    rw [he, ih]

private def row (l : ℕ) : List ℕ → List ℤ
  | [] => match l with
    | 0 => []
    | k+1 => 1 :: List.replicate k 0
  | w::ws => roll (row l ws) (List.replicate w 0)

private theorem row_ok (l : ℕ) (ws : List ℕ) (h : ∀ w∈ws,0<w) :
    row l ws = (List.range' 0 l).map (fun n => PowerSeries.coeff n (gprod ws)) := by
  induction ws with
  | nil =>
    cases l with
    | zero => rfl
    | succ k =>
      simp only [row,List.range'_succ,List.map_cons,gprod,PowerSeries.coeff_zero_one,List.cons.injEq,true_and]
      refine Eq.trans (b := (List.range' 1 k).map (fun _ => (0:ℤ))) (by simp) ?_
      apply List.map_congr_left
      intro n hn
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hn
      simpa [PowerSeries.coeff_one,show n ≠ 0 by omega]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hws : ∀ v∈ws,0<v := fun v hv => h v (by simp [hv])
    let f := fun n => PowerSeries.coeff n (gprod ws)
    let o := fun n => PowerSeries.coeff n (g w * gprod ws)
    have he (n : ℕ) : o n = if w≤n then o (n-w) + f (n-w) else 0 := step_coeff w hw _ n
    have hl : List.replicate w (0:ℤ) = (List.range' 0 w).map o := by
      refine Eq.trans (b := (List.range' 0 w).map (fun _ => (0:ℤ))) (by simp) ?_
      apply List.map_congr_left
      intro n hn
      have hn' := List.mem_range'.mp hn
      rw [he,if_neg]
      omega
    rw [row,ih hws,hl]
    change roll ((List.range' 0 l).map f) ((List.range' 0 w).map o) = _
    exact roll_ok f o w hw (fun i => by rw [he,if_pos (by omega),Nat.add_sub_cancel]) 0 l

private def totalRow (l : ℕ) : List (ℤ × List ℕ) → List ℤ
  | [] => List.replicate l 0
  | t::ts => List.zipWith (fun x y => t.1*x+y) (row l t.2) (totalRow l ts)

private theorem zip_same {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) (L : List α) :
    List.zipWith f (L.map g) (L.map h) = L.map (fun x => f (g x) (h x)) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

private theorem totalRow_ok (l : ℕ) (ts : List (ℤ × List ℕ)) (ht : ∀ t∈ts, ∀ w∈t.2,0<w) :
    totalRow l ts = (List.range' 0 l).map (fun n => PowerSeries.coeff n (series ts)) := by
  induction ts with
  | nil =>
    simp only [totalRow,series,List.map_nil,List.sum_nil,map_zero]
    rw [List.map_const',List.length_range']
  | cons t ts ih =>
    rw [totalRow,row_ok l t.2 (ht t (by simp)),ih (fun u hu => ht u (by simp [hu])),zip_same]
    simp only [series,List.map_cons,List.sum_cons,map_add,PowerSeries.coeff_C_mul]

private def newt (d0 d1 d2 d3 : ℤ) : Bool :=
  decide (0≤d0) && decide (0≤d1-d0) && decide (0≤d2-2*d1+d0) && decide (0≤d3-3*d2+3*d1-d0)

private def four (l : List ℤ) : List Bool :=
  List.zipWith (fun (p : ℤ×ℤ) (q : ℤ×ℤ) => newt p.1 p.2 q.1 q.2)
    (List.zipWith Prod.mk l (l.drop 840))
    (List.zipWith Prod.mk (l.drop 1680) (l.drop 2520))

private def side (b : Bool) (x : List ℤ) : List ℤ :=
  if b then List.zipWith (· - ·) (x.drop 2) (x.drop 1)
  else List.zipWith (· - ·) x (x.drop 1)

private def seedCheck (b : Bool) : Bool :=
  let bs := four (side b (totalRow 3362 terms))
  (List.zipWith (fun (r : ℕ) ok => if r%2=0 then ok else true)
     (List.range' 1 840) bs).all id

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem seedsTrue : seedCheck true = true ∧ seedCheck false = true := by
  decide +kernel

private def diff (b : Bool) (n : ℕ) : ℤ :=
  if b then a (n+1)-a n else a (n-1)-a n

private theorem diffRec (b : Bool) (n : ℕ) (hn : 1<n) :
    diff b (n+3360) - 4*diff b (n+2520) + 6*diff b (n+1680) - 4*diff b (n+840) + diff b n = 0 := by
  have h := recurrence n (by omega)
  cases b
  · have h' := recurrence (n-1) (by omega)
    simp only [diff,Bool.false_eq_true,if_false] at *
    have he (k : ℕ) : n+k-1 = n-1+k := by omega
    simp only [he 3360,he 2520,he 1680,he 840]
    linarith
  · have h' := recurrence (n+1) (by omega)
    simp only [diff,if_true]
    have he (k : ℕ) : n+k+1=n+1+k := by omega
    simp only [he 3360,he 2520,he 1680,he 840]
    linarith

private def stage (b : Bool) (n : ℕ) : Prop :=
  0 ≤ diff b n ∧ 0 ≤ diff b (n+840)-diff b n ∧
  0 ≤ diff b (n+1680)-2*diff b (n+840)+diff b n ∧
  0 ≤ diff b (n+2520)-3*diff b (n+1680)+3*diff b (n+840)-diff b n

private theorem stepStage (b : Bool) (n : ℕ) (hn : 1<n) (hs : stage b n) : stage b (n+840) := by
  have hr := diffRec b n hn
  unfold stage at hs ⊢
  simp only [show n+840+840=n+1680 by omega, show n+840+1680=n+2520 by omega,
    show n+840+2520=n+3360 by omega]
  obtain ⟨h0,h1,h2,h3⟩ := hs
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem allStage (b : Bool) (base : ∀ n, 0<n → n≤840 → Even n → stage b n) (n : ℕ) (hn : 0<n)
    (he : Even n) : stage b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤840
    · exact base n hn h he
    · have hpos : 1<n-840 := by rw [Nat.even_iff] at he; omega
      have e : n-840+840=n := by omega
      rw [← e]
      apply stepStage b _ hpos
      apply ih _ (by omega) (by omega)
      rw [Nat.even_iff] at he ⊢
      omega

private theorem valid_terms : ∀ t ∈ terms, ∀ w∈t.2,0<w := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false]
  intro t h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem total_get (i : ℕ) (hi : i<3362) : (totalRow 3362 terms)[i]? = some (a i) := by
  rw [totalRow_ok _ _ valid_terms,List.getElem?_map,List.getElem?_range' hi]
  simp [a]

private theorem side_get (b : Bool) (i : ℕ) (hi : i<3360) :
    (side b (totalRow 3362 terms))[i]? = some (diff b (i+1)) := by
  cases b <;>
    simp only [side,diff,Bool.false_eq_true,if_false,if_true,List.getElem?_zipWith,List.getElem?_drop,
      total_get i (by omega), total_get (i+1) (by omega),total_get (i+2) (by omega),
      Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm 1 i, Nat.add_comm 2 i]

private theorem baseStage (b : Bool) (n : ℕ) (hn : 0<n) (hb : n≤840) (he : Even n) : stage b n := by
  have hcheck : seedCheck b = true := by cases b; exact seedsTrue.2; exact seedsTrue.1
  let i := n-1
  have he' : i+1=n := by dsimp [i]; omega
  have hmod : n%2=0 := Nat.even_iff.mp he
  have hx : i<840 := by dsimp [i]; omega
  let ds := side b (totalRow 3362 terms)
  let value := newt (diff b n) (diff b (n+840)) (diff b (n+1680)) (diff b (n+2520))
  have hs : (four ds)[i]? = some value := by
    change (four (side b (totalRow 3362 terms)))[i]? = _
    simp only [four,List.getElem?_zipWith,List.getElem?_drop,
      side_get b i (by omega),side_get b (840+i) (by omega),side_get b (1680+i) (by omega),
      side_get b (2520+i) (by omega)]
    congr 1
    unfold value
    rw [he',show 840+i+1=n+840 by omega,show 1680+i+1=n+1680 by omega,show 2520+i+1=n+2520 by omega]
  have hm : value ∈ List.zipWith (fun (r : ℕ) ok => if r%2=0 then ok else true) (List.range' 1 840) (four ds) := by
    apply List.mem_of_getElem? (i := i)
    simp only [List.getElem?_zipWith,List.getElem?_range' hx,hs,one_mul,Nat.add_comm 1 i,he',hmod,if_true]
  have hh := List.all_eq_true.mp hcheck value hm
  change value = true at hh
  simpa only [value,newt,Bool.and_eq_true,decide_eq_true_eq,and_assoc,stage] using hh


 theorem target_le (n : ℕ) (hn : 0<n) (he : Even n) :
    (target n).card ≤ (target (n-1)).card ∧ (target n).card ≤ (target (n+1)).card := by
  have count (k : ℕ) : ((target k).card : ℤ) = a k := by rw [← cast_target]; exact inclusive_count k
  have hm := (allStage false (baseStage false) n hn he).1
  have hp := (allStage true (baseStage true) n hn he).1
  simp only [diff,Bool.false_eq_true,if_false] at hm
  simp only [diff,if_true] at hp
  rw [← count (n-1),← count n] at hm
  rw [← count (n+1),← count n] at hp
  constructor <;> omega
end
end Dec02A275972

private theorem targetEq (n : ℕ) :
    Dec02A275972.target n =
    (((Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter
        (fun s => s.card = 4)) := by
  unfold Dec02A275972.target Dec02A275972.good
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem OMA.solution : OMA.R_oeis_a275972_R1.H1 := by
  unfold OMA.R_oeis_a275972_R1.H1
  dsimp only
  intro n hn he
  simpa only [targetEq] using Dec02A275972.target_le n hn he
