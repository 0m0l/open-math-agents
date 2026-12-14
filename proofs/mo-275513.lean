import OMAStatements.S_mo_275513

open OMA.S_mo_275513
namespace GridBound
abbrev Pt := ℤ × ℤ
def FreeS (A : Finset Pt) := ∀ a b c, a ∈ A → b ∈ A → c ∈ A → ¬ Acute a b c
def quo (s : ℕ) (a : Pt) : Pt := (a.1/(s:ℤ), a.2/(s:ℤ))
def Cap (s L : ℕ) := ∀ (A : Finset Pt) (p : Pt), FreeS A → (∀ x ∈ A, quo s x = p) → A.card ≤ L
abbrev digit (b j : ℕ) (x : ℤ) := x / ((b^j:ℕ):ℤ)
def Middle (A : Finset Pt) (b j : ℕ) (a : Pt) := ∃ l r : ℤ, (l,a.2) ∈ A ∧ (r,a.2) ∈ A ∧ digit b (j+1) l = digit b (j+1) a.1 ∧ digit b (j+1) r = digit b (j+1) a.1 ∧ digit b j l + 2 ≤ digit b j a.1 ∧ digit b j a.1 + 2 ≤ digit b j r
lemma digitAdd (b j t : ℕ) (x : ℤ) : digit b j x / ((b^t:ℕ):ℤ) = digit b (j+t) x := by simp [digit, pow_add, Int.ediv_ediv_of_nonneg]
lemma digitSucc (b j : ℕ) (x : ℤ) : digit b j x / (b:ℤ) = digit b (j+1) x := by simpa using digitAdd b j 1 x
lemma qmul (s t : ℕ) (a : Pt) : quo t (quo s a) = quo (s*t) a := by simp [quo, Int.ediv_ediv_of_nonneg]
lemma freeSub {A B : Finset Pt} (h : FreeS A) (hB : B ⊆ A) : FreeS B := fun _ _ _ ha hb hc => h _ _ _ (hB ha) (hB hb) (hB hc)
lemma fiberCount {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) (k : ℕ) (h : ∀ p, ∀ B ⊆ A, (∀ x ∈ B, f x=p) → B.card ≤ k) : A.card ≤ (A.image f).card*k := by
  classical
  calc A.card = ∑ p ∈ A.image f, (A.filter (fun x => f x=p)).card := Finset.card_eq_sum_card_image f A
       _ ≤ ∑ p ∈ A.image f, k := Finset.sum_le_sum (fun p _ => h p _ (Finset.filter_subset ..) (by simp +contextual))
       _ = _ := by simp
lemma imall {α β : Type} [DecidableEq β] {A : Finset α} {f : α → β} {P : β → Prop} (h : ∀ a∈A, P (f a)) : ∀ y ∈ A.image f, P y := by intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact h x hx
lemma divRange {s : ℕ} (hs : 0 < s) (x : ℤ) : x/(s:ℤ)*s ≤ x ∧ x < (x/(s:ℤ)+1)*s := by
  have h : (0:ℤ) < s := by exact_mod_cast hs
  exact ⟨Int.ediv_mul_le _ (by omega), (Int.lt_mul_of_ediv_lt h (by omega : x/(s:ℤ)<x/s+1))⟩
lemma divGap {s : ℕ} (hs : 0<s) {x y : ℤ} (h : x/(s:ℤ)+2 ≤ y/(s:ℤ)) : (s:ℤ) ≤ y-x := by
  have h₁ := (divRange hs x).2
  have h₂ := (divRange hs y).1
  have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg s : (0:ℤ) ≤ s)
  linarith
lemma divClose {s : ℕ} (hs : 0<s) {x y : ℤ} (h : x/(s:ℤ)=y/s) : |y-x| < (s:ℤ) := by
  have h₁ := divRange hs x
  have h₂ := divRange hs y
  rw [h] at h₁
  rcases h₁ with ⟨_,_⟩; rcases h₂ with ⟨_,_⟩; rw [abs_lt]; constructor <;> linarith
lemma quotnear {s : ℕ} (hs : 0<s) {x y : ℤ} (h : |y-x| ≤ 2*(s:ℤ)) : y/(s:ℤ) ∈ Finset.Icc (x/(s:ℤ)-3) (x/s+3) := by
  rcases divRange hs x with ⟨a,b⟩; rcases divRange hs y with ⟨c,d⟩
  have hp : (0:ℤ)<s := by exact_mod_cast hs
  rw [abs_le] at h
  rcases h with ⟨h,h'⟩
  apply Finset.mem_Icc.mpr
  constructor <;> by_contra! hn <;> have ht := mul_lt_mul_of_pos_right hn hp <;> linarith
lemma oneDim {s : ℕ} (hs : 0<s) (A : Finset ℤ) (p : ℤ) (h : ∀ x∈A, x/(s:ℤ)=p) : A.card ≤ s := by
  have ha : A ⊆ Finset.Ico (p*s) ((p+1)*s) := by
    intro x hx; apply Finset.mem_Ico.mpr; simpa only [h x hx] using divRange hs x
  simpa [add_mul] using Finset.card_le_card ha
lemma capTriv {s : ℕ} (hs : 0<s) : Cap s (s^2) := by
  intro A p _ ha
  let I (i : ℤ) := Finset.Ico (i*s) ((i+1)*s)
  have hsub : A ⊆ (I p.1) ×ˢ (I p.2) := by
    intro x hx
    have h := ha x hx
    have h₁ := divRange hs x.1
    have h₂ := divRange hs x.2
    have := congrArg Prod.fst h
    have := congrArg Prod.snd h
    dsimp [quo] at *
    simp only [Finset.mem_product, Finset.mem_Ico, I]
    grind
  calc A.card ≤ _ := Finset.card_le_card hsub
       _ = s^2 := by simp [I, add_mul, pow_two]
lemma inSqRange (a : Pt) (v : ℝ × ℝ) : InSq a v ↔
    ((a.1:ℝ)-1/2 ≤ v.1 ∧ v.1 ≤ (a.1:ℝ)+1/2) ∧
      ((a.2:ℝ)-1/2 ≤ v.2 ∧ v.2 ≤ (a.2:ℝ)+1/2) := by
  simp only [InSq, abs_le]
  constructor <;> rintro ⟨⟨a₁,a₂⟩, b₁,b₂⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma qcoord {s : ℕ} (hs : 0<s) (a : ℤ) (v : ℝ)
    (ha : (a:ℝ)-1/2 ≤ v) (hb : v ≤ (a:ℝ)+1/2) :
    ((a/(s:ℤ):ℤ):ℝ)-1/2 ≤ (v+1/2)/(s:ℝ)-1/2 ∧
      (v+1/2)/(s:ℝ)-1/2 ≤ ((a/(s:ℤ):ℤ):ℝ)+1/2 := by
  have hreal : (0:ℝ)<s := by exact_mod_cast hs
  rcases divRange hs a with ⟨h₁,h₂⟩
  have h₃ : a+1 ≤ (a/(s:ℤ)+1)*s := by omega
  have hc : ((a/(s:ℤ):ℤ):ℝ)*s ≤ a := by exact_mod_cast h₁
  have hd : (a:ℝ)+1 ≤ (((a/(s:ℤ):ℤ):ℝ)+1)*s := by exact_mod_cast h₃
  constructor
  · exact sub_le_sub_right ((le_div_iff₀ hreal).2 (by linarith)) _
  · rw [sub_le_iff_le_add, div_le_iff₀ hreal]
    linarith
lemma qcell {s : ℕ} (hs : 0<s) {a : Pt} {v : ℝ × ℝ} (hv : InSq a v) :
    InSq (quo s a) ((v.1+1/2)/(s:ℝ)-1/2, (v.2+1/2)/(s:ℝ)-1/2) := by
  rcases (inSqRange a v).mp hv with ⟨⟨a₁,a₂⟩, b₁,b₂⟩
  exact (inSqRange _ _).mpr ⟨qcoord hs _ _ a₁ a₂, qcoord hs _ _ b₁ b₂⟩
lemma freeImage {A : Finset Pt} (hA : FreeS A) {s : ℕ} (hs : 0<s) : FreeS (A.image (quo s)) := by
  intro a b c ha hb hc ht
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hc
  apply hA a b c ha' hb' hc'
  intro u v w hu hv hw
  have h := ht _ _ _ (qcell hs hu) (qcell hs hv) (qcell hs hw)
  simp [dot] at h ⊢
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hh : 0 < (s:ℝ)^2 := by positivity
  constructor
  · convert mul_pos h₁ hh using 1 <;> first | rfl | (field_simp; ring)
  constructor
  · convert mul_pos h₂ hh using 1 <;> first | rfl | (field_simp; ring)
  · convert mul_pos h₃ hh using 1 <;> first | rfl | (field_simp; ring)
lemma capPow {s L : ℕ} (hs : 0<s) (h : Cap s L) (n : ℕ) : Cap (s^n) (L^n) := by
  induction n with
  | zero =>
    intro A p _ hA
    simp only [pow_zero, quo, Nat.cast_one, Int.ediv_one, Prod.mk.eta] at hA ⊢
    exact Finset.card_le_one.mpr (fun a ha b hb => (hA a ha).trans (hA b hb).symm)
  | succ n ih =>
    intro A p hA hh
    have h₁ := fiberCount A (quo s) L (fun y B hB => h B y (freeSub hA hB))
    have h₂ := ih (A.image (quo s)) p (freeImage hA hs) (by intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; simpa [qmul, pow_succ'] using hh x hx)
    rw [pow_succ]; exact h₁.trans (Nat.mul_le_mul_right _ h₂)
lemma baseDot (u v s t w H : ℝ) (hu : w-1 ≤ u) (hv : w-1 ≤ v) (hs : |s| ≤ 1) (ht : |t| ≤ H+1) (hw : 8 ≤ w) (hH : 8*H ≤ w*w) : 0 < u*v+s*t := by
  have h := mul_le_mul hu hv (by linarith) (by linarith)
  have h' := mul_le_mul hs ht (abs_nonneg t) (by norm_num)
  rw [← abs_mul] at h'
  nlinarith [neg_abs_le (s*t), sq_nonneg (w-4)]
lemma stabBase (l r x y h w : ℤ) (hl : w ≤ x-l) (hr : w ≤ r-x) (hw : 8 ≤ w) (hh : 2*(r-l) ≤ |h-y|) (hH : 8*|h-y| ≤ w*w) : Acute (l,y) (r,y) (x,h) := by
  intro a b c ha hb hc
  rcases (inSqRange _ _).mp ha with ⟨⟨ha₁, ha₂⟩, ha₃, ha₄⟩
  rcases (inSqRange _ _).mp hb with ⟨⟨hb₁, hb₂⟩, hb₃, hb₄⟩
  rcases (inSqRange _ _).mp hc with ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩
  dsimp [dot] at *
  let H : ℝ := |(h:ℝ)-y|
  have hl' : (w:ℝ) ≤ x-l := by exact_mod_cast hl
  have hr' : (w:ℝ) ≤ r-x := by exact_mod_cast hr
  have hw' : (8:ℝ) ≤ w := by exact_mod_cast hw
  have hh' : 2*((r:ℝ)-l) ≤ H := by dsimp [H]; exact_mod_cast hh
  have hH' : 8*H ≤ (w:ℝ)*w := by dsimp [H]; exact_mod_cast hH
  have h₁ : (h:ℝ)-y ≤ H := le_abs_self _
  have h₂ : -H ≤ (h:ℝ)-y := neg_abs_le _
  constructor
  · apply baseDot _ _ _ _ w H <;> first | assumption | apply abs_le.mpr <;> constructor <;> linarith | linarith
  constructor
  · rw [show (a.1-b.1)*(c.1-b.1) = (b.1-a.1)*(b.1-c.1) by ring]
    apply baseDot _ _ _ _ w H <;> first | assumption | apply abs_le.mpr <;> constructor <;> linarith | linarith
  · have ht : (c.1-a.1)*(b.1-c.1) ≤ ((r:ℝ)-l+1)*((r:ℝ)-l+1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    by_cases hy : (y:ℝ) ≤ h
    · have he : H=(h:ℝ)-y := abs_of_nonneg (by linarith)
      have h' : ((r:ℝ)-l+2)*((r:ℝ)-l+2) ≤ (c.2-a.2)*(c.2-b.2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
    · have he : H= -((h:ℝ)-y) := abs_of_nonpos (by linarith)
      have h' : ((r:ℝ)-l+2)*((r:ℝ)-l+2) ≤ (a.2-c.2)*(b.2-c.2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
lemma locate {A : Finset Pt} {b j t : ℕ} (hb : 8≤b) (hj : t+1≤j) (hA : FreeS A) {a z : Pt} (hz : z∈A) (hm : Middle A b j a) (hx : digit b j a.1 = digit b j z.1) (hy : digit b (j+t) a.2 = digit b (j+t) z.2) : |z.2 - a.2| ≤ 2*((b^(j+1):ℕ):ℤ) := by
  have hb' : 0<b := by omega
  obtain ⟨l,r,hl,hr,hpl,hpr,hxl,hxr⟩ := hm
  have hp := divClose (pow_pos hb' (j+1)) (hpl.trans hpr.symm)
  have h₁ := divGap (pow_pos hb' j) (hxl.trans_eq (by rw [hx]))
  have h₂ := divGap (pow_pos hb' j) (by simpa only [← hx] using hxr : digit b j z.1 + 2 ≤ digit b j r)
  have h₃ := divClose (pow_pos hb' (j+t)) hy
  have hc : 8*b^t ≤ b^j := calc
    _ ≤ b*b^t := Nat.mul_le_mul_right _ hb
    _ = b^(t+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hj
  have hc' : (8:ℤ)*(b^t:ℕ) ≤ (b^j:ℕ) := by exact_mod_cast hc
  by_contra! hn
  apply hA _ _ _ hl hr hz
  apply stabBase _ _ _ _ _ (b^j:ℕ) h₁ h₂
  · exact_mod_cast (show 8 ≤ b^j by have := pow_pos hb' t; omega)
  · linarith [le_abs_self (r-l)]
  · rw [pow_add, Nat.cast_mul] at h₃
    nlinarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (b^j) : (0:ℤ) ≤ (b^j:ℕ))]
lemma noMiddle {A : Finset Pt} {b j : ℕ} {y p : ℤ} (S : Finset ℤ) (h : ∀ x∈S, ∃ a∈A, a.2=y ∧ digit b j a.1 = x ∧ digit b (j+1) a.1=p ∧ ¬Middle A b j a) : S.card ≤ 4 := by
  classical
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  let lo := S.min' ne
  let hi := S.max' ne
  have ⟨u,hu,uy,ux,up,_⟩ := h lo (S.min'_mem ne)
  have ⟨v,hv,vy,vx,vp,_⟩ := h hi (S.max'_mem ne)
  have hs : S ⊆ Finset.Icc lo (lo+1) ∪ Finset.Icc (hi-1) hi := by
    intro x hx
    have ⟨a,ha,ay,ax,ap,an⟩ := h x hx
    have h₁ : lo ≤ x := S.min'_le _ hx
    have h₂ : x ≤ hi := S.le_max' _ hx
    simp only [Finset.mem_union, Finset.mem_Icc]; by_contra! hh
    apply an
    refine ⟨u.1,v.1,?_,?_,up.trans ap.symm,vp.trans ap.symm,?_,?_⟩
    · rwa [ay, ←uy, Prod.mk.eta]
    · rwa [ay, ←vy, Prod.mk.eta]
    · omega
    · omega
  have ht := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  simp only [Int.card_Icc] at ht
  omega
lemma middleCount {A S : Finset Pt} {b j t n L : ℕ} {p : Pt} (hb : 8≤b) (hj : t+1≤j) (hn : j+t≤n) (hA : FreeS A) (hs : S ⊆ A) (hm : ∀ x∈S, Middle A b j x) (hp : ∀ x∈S, quo (b^n) x=p) (hc : ∀ i, Cap (b^i) (L^i)) : S.card ≤ 7*b^t*L^(n-t+1) := by
  have bpos : 0<b := by omega
  have hcoarse : (S.image (quo (b^(j+t)))).card ≤ L^(n-(j+t)) := hc _ _ p (freeImage (freeSub hA hs) (pow_pos bpos _)) (imall (by intro x hx; rw [qmul, ←pow_add, show j+t+(n-(j+t))=n by omega]; exact hp x hx))
  have hcount := fiberCount S (quo (b^(j+t))) (b^t*(7*L^(j+1))) (by
    intro u B hB hu
    let f (x : Pt) := digit b j x.1
    have hbc : (B.image f).card ≤ b^t := oneDim (pow_pos bpos _) _ u.1 (imall (by intro z hz; change digit b j z.1 / _ = _; rw [digitAdd]; exact congrArg Prod.fst (hu z hz)))
    apply (fiberCount B f (7*L^(j+1)) ?_).trans (Nat.mul_le_mul_right _ hbc)
    intro v D hD hv
    rcases D.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨a,ha⟩ := hne
    let g := quo (b^(j+1))
    let w := digit b (j+1) a.2
    have hdsub : D.image g ⊆ ({(v/(b:ℤ))} : Finset ℤ) ×ˢ Finset.Icc (w-3) (w+3) := by
      apply imall
      intro z hz
      have hh := locate hb hj hA (hs (hB (hD hz))) (hm a (hB (hD ha))) ((hv a ha).trans (hv z hz).symm) (congrArg Prod.snd ((hu a (hD ha)).trans (hu z (hD hz)).symm))
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton.mpr ?_, quotnear (pow_pos bpos _) hh⟩
      change digit b (j+1) z.1 = _
      rw [←digitSucc, ←hv z hz]
    have hdcard : (D.image g).card ≤ 7 := by
      have := Finset.card_le_card hdsub
      simp [Int.card_Icc] at this
      omega
    exact (fiberCount D g _ (fun w E hE => hc _ E w (freeSub hA (hE.trans (hD.trans (hB.trans hs)))))).trans (Nat.mul_le_mul_right _ hdcard))
  calc S.card ≤ _ := hcount.trans (Nat.mul_le_mul_right _ hcoarse)
       _ = _ := by rw [show n-t+1=(n-(j+t))+(j+1) by omega, pow_add]; ring
lemma sparseCount {A S : Finset Pt} {b t k n : ℕ} {p : Pt} (hb : 0<b) (hn : n=t+1+k+t) (hs : S ⊆ A) (hm : ∀ x∈S, ∀ i<k, ¬Middle A b (t+1+i) x) (hp : ∀ x∈S, quo (b^n) x=p) : S.card ≤ b^(n+2*t+1)*4^k := by
  have hY : (S.image Prod.snd).card ≤ b^n := oneDim (pow_pos hb _) _ p.2 (imall (by intro x hx; exact congrArg Prod.snd (hp x hx)))
  have cc := fiberCount S Prod.snd (b^(2*t+1)*4^k) (by
    intro y R hR hy
    let Q (j : ℕ) := R.image (fun a => digit b j a.1)
    have qeq (j u : ℕ) : (Q j).image (fun x => x/((b^u:ℕ):ℤ)) = Q (j+u) := by simp only [Q, Finset.image_image, Function.comp_def, digitAdd]
    have top : (Q (t+1+k)).card ≤ b^t := oneDim (pow_pos hb t) _ p.1 (imall (by intro a ha; rw [digitAdd, ←hn]; exact congrArg Prod.fst (hp a (hR ha))))
    have steps : ∀ i ≤ k, (Q (t+1)).card ≤ (Q (t+1+i)).card * 4^i := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        let j := t+1+i
        have cc := fiberCount (Q j) (fun x => x/(b:ℤ)) 4 (by
          intro u D hD hu
          apply noMiddle (A:=A) (b:=b) (j:=j) (y:=y) (p:=u)
          intro z hz
          obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hD hz)
          exact ⟨a, hs (hR ha),hy a ha, he, by rw [←digitSucc, he]; exact hu z hz, hm a (hR ha) i (by omega)⟩)
        have eq := qeq j 1
        simp only [pow_one] at eq
        rw [eq] at cc
        exact (ih (by omega)).trans ((Nat.mul_le_mul_right (4^i) cc).trans_eq (by dsimp [j]; rw [pow_succ']; ring))
    have low := fiberCount (Q 0) (fun x => x/((b^(t+1):ℕ):ℤ)) (b^(t+1)) (fun u D _ => oneDim (pow_pos hb _) D u)
    rw [qeq, zero_add] at low
    have hc : (Q 0).card = R.card := by
      apply Finset.card_image_of_injOn
      intro a ha b' hb' he
      exact Prod.ext (by simpa [digit] using he) ((hy a ha).trans (hy b' hb').symm)
    rw [←hc]
    calc (Q 0).card ≤ _ := low.trans (Nat.mul_le_mul_right _ ((steps k le_rfl).trans (Nat.mul_le_mul_right _ top)))
         _ = _ := by rw [show 2*t+1=t+(t+1) by omega, pow_add]; ring)
  calc S.card ≤ _ := cc.trans (Nat.mul_le_mul_right _ hY)
       _ = _ := by rw [show n+2*t+1=n+(2*t+1) by omega, pow_add]; ring
lemma capSplit {b t k n L : ℕ} (hb : 8≤b) (hn : n=t+1+k+t) (hc : ∀ i, Cap (b^i) (L^i)) : Cap (b^n) (b^(n+2*t+1)*4^k + k*(7*b^t*L^(n-t+1))) := by
  classical
  intro A p hA hp
  let S := A.filter (fun x => ∀ i<k, ¬Middle A b (t+1+i) x)
  let F (i : ℕ) := A.filter (Middle A b (t+1+i))
  have hs : A ⊆ S ∪ (Finset.range k).biUnion F := by
    intro x hx; simp [S,F,hx]
    by_cases h : ∃ i<k, Middle A b (t+1+i) x
    · exact Or.inr h
    · exact Or.inl (fun i hi hm => h ⟨i,hi,hm⟩)
  have hS := sparseCount (p:=p) (b:=b) (by omega) hn (Finset.filter_subset _ _ : S ⊆ A) (by intro x hx; exact (Finset.mem_filter.mp hx).2) (fun x hx => hp x (Finset.mem_filter.mp hx).1)
  have hF (i : ℕ) (hi : i ∈ Finset.range k) : (F i).card ≤ 7*b^t*L^(n-t+1) := middleCount (j:=t+1+i) (p:=p) hb (by omega) (by have := Finset.mem_range.mp hi; omega) hA (Finset.filter_subset ..) (by intro x hx; exact (Finset.mem_filter.mp hx).2) (fun x hx => hp x (Finset.mem_filter.mp hx).1) hc
  calc A.card ≤ _ := (Finset.card_le_card hs).trans (Finset.card_union_le ..)
       _ ≤ _ := Nat.add_le_add hS (Finset.card_biUnion_le.trans (Finset.sum_le_sum hF))
       _ = _ := by simp
lemma capLE {s L K : ℕ} (h : Cap s L) (hL : L≤K) : Cap s K := fun A p hA hp => (h A p hA hp).trans hL
lemma improvement {v t d : ℕ} (ht : 8≤t) (hv : 8≤v) (h4 : 4^(t*t)≤v) (h7 : 7*(t*t)≤v) (hd : (t+1)^2 + 8*(t+1) ≤ d) (hc : Cap (v^((t+1)^2)) (v^(d+1))) : Cap ((v^((t+1)^2))^((t+1)^2)) ((v^((t+1)^2))^d) := by
  let n := (t+1)^2
  let b := v^n
  let k := t*t
  have hn : n=t+1+k+t := by dsimp [n,k]; ring
  have hb : v≤b := by dsimp [b]; simpa using (Nat.pow_le_pow_right (by omega : 0<v) (by omega : 1≤n))
  have hd' : n+8*(t+1) ≤ d := hd
  have hd₀ : 1 ≤ d := by omega
  have small : b^(n+2*t+1)*4^k ≤ b^(d-1) := calc
    _ ≤ b^(n+2*t+1)*b := Nat.mul_le_mul_left _ (h4.trans hb)
    _ = _ := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have middle : k*(7*b^t*(v^(d+1))^(n-t+1)) ≤ b^(d-1) := calc
    _ = (7*k)*b^t*(v^(d+1))^(n-t+1) := by ring
    _ ≤ b*b^t*(v^(d+1))^(n-t+1) := by gcongr; exact h7.trans hb
    _ = v^(n+n*t+(d+1)*(n-t+1)) := by dsimp [b]; simp [pow_add, pow_mul, mul_assoc]
    _ ≤ v^(n*(d-1)) := by
      apply Nat.pow_le_pow_right (by omega)
      have hn' : n-t+1+t=n+1 := by omega
      have hd₁ : d-1+1=d := by omega
      have hmul := Nat.mul_le_mul_right (t-1) hd'
      have ht' : t-1+1=t := by omega
      clear hc small
      dsimp [n] at *
      zify at *
      nlinarith
    _ = _ := pow_mul ..
  apply capLE (capSplit (hv.trans hb) hn (capPow (s:=b) (by omega) hc))
  calc _ ≤ b^(d-1)+b^(d-1) := Nat.add_le_add small middle
       _ ≤ b^(d-1)*b := by have := Nat.mul_le_mul_left (b^(d-1)) (by omega : 2≤b); omega
       _ = _ := by rw [←pow_succ, Nat.sub_add_cancel hd₀]
lemma findCap {t : ℕ} (ht : 8≤t) : ∃ v : ℕ, 8≤v ∧ Cap (v^((t+1)^2)) (v^((t+1)^2+8*(t+1))) := by
  classical
  let n := (t+1)^2
  let m := 8+4^(t*t)+7*(t*t)
  let P (d : ℕ) := ∃ v : ℕ, m ≤ v ∧ Cap (v^n) (v^d)
  have ex : ∃ d, P d := ⟨n*2, m, le_rfl, by rw [pow_mul]; apply capTriv; dsimp [m]; positivity⟩
  let d := Nat.find ex
  have spec : ∃ v : ℕ, m ≤ v ∧ Cap (v^n) (v^d) := Nat.find_spec ex
  obtain ⟨v,hv,hc⟩ := spec
  have hv' : 8≤v := (Nat.le_add_right 8 _).trans ((Nat.le_add_right _ _).trans hv)
  have h₄ : 4^(t*t)≤v := (Nat.le_add_left _ 8).trans ((Nat.le_add_right _ _).trans hv)
  have h₇ : 7*(t*t)≤v := (Nat.le_add_left _ _).trans hv
  have hh : d≤n+8*(t+1) := by
    by_contra! hn
    have hstep := improvement (t:=t) (v:=v) (d:=d-1) ht hv' h₄ h₇ (by change n+_≤_; omega) (by rwa [Nat.sub_add_cancel (by omega : 1≤d)])
    have hvb : v≤v^n := by simpa using (Nat.pow_le_pow_right (by omega : 0<v) (by dsimp [n]; nlinarith : 1≤n))
    exact Nat.find_min ex (show d-1<d by omega) ⟨v^n,hv.trans hvb,hstep⟩
  exact ⟨v,hv',capLE hc (Nat.pow_le_pow_right (by omega) hh)⟩
end GridBound
open GridBound

theorem OMA.solution : type_of% @OMA.S_mo_275513.main := by
  intro ε hε
  obtain ⟨t,ht⟩ := exists_nat_gt (max (8:ℝ) (8/ε))
  have ht₁ : (8:ℝ)<t := lt_of_le_of_lt (le_max_left ..) ht
  have ht₂ := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right ..) ht)
  obtain ⟨v,hv,hc⟩ := findCap (t:=t) (by exact_mod_cast ht₁.le)
  let n := (t+1)^2
  let d := n+8*(t+1)
  let M := v^n
  let L := v^d
  have hv₁ : 0<v := by omega
  have hv₂ : (1:ℝ) ≤ v := by exact_mod_cast (by omega : 1≤v)
  have hn₁ : 1≤n := Nat.one_le_iff_ne_zero.mpr (by dsimp [n]; positivity)
  have hM : 1<M := lt_of_lt_of_le (by omega : 1<v) (by simpa using Nat.pow_le_pow_right hv₁ hn₁)
  have hd : (d:ℝ) ≤ (n:ℝ)*(1+ε) := by dsimp [d,n]; push_cast; nlinarith [mul_nonneg (show (0:ℝ)≤t+1 by positivity) (show 0≤(t:ℝ)*ε-8 by linarith)]
  have hL : (L:ℝ) ≤ (M:ℝ)^(1+ε) := by
    dsimp only [L,M]; push_cast
    rw [← Real.rpow_natCast (v:ℝ) d, ← Real.rpow_natCast (v:ℝ) n, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hv₂ hd
  refine Asymptotics.isBigO_iff.mpr ⟨(L:ℝ), Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  let i := Nat.log M N
  have hlow : M^i ≤ N := Nat.pow_log_le_self _ (by omega)
  have hhi : N<M^(i+1) := Nat.lt_pow_succ_log_self hM _
  have hcA : lam N ≤ L^(i+1) := by
    unfold lam
    apply csSup_le'
    rintro k ⟨A,hAg,hA,rfl⟩
    apply capPow (s:=M) (L:=L) (by omega) hc (i+1) A (0,0) (by intro a b c ha hb hc; exact hA a ha b hb c hc)
    intro x hx
    have hh := Finset.mem_product.mp (hAg hx)
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hh.1
    obtain ⟨hl',hr'⟩ := Finset.mem_Icc.mp hh.2
    have he : (N:ℤ) < (M^(i+1):ℕ) := by exact_mod_cast hhi
    exact Prod.ext (Int.ediv_eq_zero_of_lt (by omega) (by omega)) (Int.ediv_eq_zero_of_lt (by omega) (by omega))
  calc (lam N:ℝ) ≤ (L:ℝ)^(i+1) := by exact_mod_cast hcA
       _ = L*(L:ℝ)^i := pow_succ' ..
       _ ≤ L*((M:ℝ)^(1+ε))^i := by gcongr
       _ = L*((M:ℝ)^i)^(1+ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (1+ε), Real.rpow_mul (by positivity), Real.rpow_natCast]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow) (by linarith)) (by positivity)
