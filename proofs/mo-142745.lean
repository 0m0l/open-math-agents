import OMAStatements.S_mo_142745

namespace OMA.M142745
open OMA.S_mo_142745 MvPolynomial
open scoped BigOperators
variable {k : Type*} [Field k]
abbrev V := Fin 4
abbrev R (k : Type*) [Field k] := Coord k
noncomputable abbrev φ : R k →+* Frac k := algebraMap _ _
abbrev Exp := V →₀ ℕ
noncomputable def E (S : Finset V) (m : ℕ) : Exp :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ S then m else 0)
@[simp] lemma E_apply (S : Finset V) (m : ℕ) (i : V) : E S m i = if i ∈ S then m else 0 := by
  simp [E]
noncomputable abbrev D (a : Exp) : R k := monomial a 1
lemma D_add (a b : Exp) : (D (a+b) : R k) = D a * D b := by
  simp [D, monomial_mul]
lemma D_ne (a : Exp) : (D a : R k) ≠ 0 := by simp [D]
lemma xpow (i : V) (m : ℕ) : (X i : R k)^m = D (Finsupp.single i m) := by
  rw [X,monomial_pow]
  simp [D, Finsupp.smul_single]
lemma E_single (i : V) (m : ℕ) : E {i} m = Finsupp.single i m := by
  ext j
  by_cases h : i=j <;> simp [h, eq_comm]
lemma E_pair (i j : V) (h : i ≠ j) (m : ℕ) : E {i,j} m = Finsupp.single i m + Finsupp.single j m := by
  ext l
  by_cases h₁ : i=l <;> by_cases h₂ : j=l <;> simp_all [eq_comm]
lemma E_le {S T : Finset V} (h : S ⊆ T) {m n : ℕ} (hm : m ≤ n) : E S m ≤ E T n := by
  intro i
  by_cases hi : i ∈ S
  · simp [hi, h hi, hm]
  · simp [hi]
lemma E_split (S : Finset V) (N : ℕ) : E (Finset.univ \ S) N + E S N = E Finset.univ N := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

def Loc (A : Ideal (R k)) (S : Finset V) (r : Frac k) : Prop :=
  ∃ (m : ℕ) (p : R k), p ∈ A ∧ r * φ (D (E S m)) = φ p

lemma inj : Function.Injective (φ (k := k)) := IsFractionRing.injective _ _
lemma φne {p : R k} (hp : p ≠ 0) : φ p ≠ 0 := by
  intro h; apply hp; exact inj (by simpa using h)
lemma φD_ne (a : Exp) : φ (D (k := k) a) ≠ 0 := φne (D_ne a)
lemma clear (A : Ideal (R k)) {a b : Exp} (hab : a ≤ b) {r : Frac k} {p : R k}
    (hp : p ∈ A) (hr : r * φ (D a) = φ p) :
    ∃ q ∈ A, r * φ (D b) = φ q := by
  refine ⟨p * D (b-a), Ideal.mul_mem_right _ _ hp, ?_⟩
  have h : D b = (D a : R k) * D (b-a) := by rw [← D_add, add_tsub_cancel_of_le hab]
  rw [h, map_mul, map_mul, ← mul_assoc, hr]

lemma normalize {A : Ideal (R k)} {S : Finset V} {r : Frac k} {m : ℕ} {p : R k}
    (hp : p ∈ A) (hr : r * φ (D (E S m)) = φ p) (N : ℕ) (hm : m ≤ N) :
    ∃ q ∈ A, r * φ (D (E S N)) = φ q :=
  clear A (E_le (fun _ h => h) hm) hp hr

lemma locSub {A : Ideal (R k)} {S : Finset V} {r s : Frac k}
    (hr : Loc A S r) (hs : Loc A S s) : Loc A S (r-s) := by
  obtain ⟨m,p,hp,hr⟩ := hr
  obtain ⟨n,q,hq,hs⟩ := hs
  obtain ⟨a,ha,hr⟩ := normalize hp hr (max m n) (le_max_left ..)
  obtain ⟨b,hb,hs⟩ := normalize hq hs (max m n) (le_max_right ..)
  refine ⟨max m n, a-b,A.sub_mem ha hb,?_⟩
  rw [sub_mul,hr,hs,map_sub]

lemma locMono {A B : Ideal (R k)} {S T : Finset V} {r : Frac k}
    (h : A ≤ B) (hst : S ⊆ T) (hr : Loc A S r) : Loc B T r := by
  obtain ⟨m,p,hp,hr⟩ := hr
  obtain ⟨q,hq,he⟩ := clear B (E_le hst le_rfl) (h hp) hr
  exact ⟨m,q,hq,he⟩

lemma locPoly {A : Ideal (R k)} {S : Finset V} {p : R k} (hp : p ∈ A) : Loc A S (φ p) := by
  refine ⟨0,p,hp,?_⟩
  have h : E S 0 = 0 := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  simp [h,D]

lemma locZero (A : Ideal (R k)) (S : Finset V) : Loc A S 0 := by
  simpa using locPoly (S := S) A.zero_mem

lemma locAdd {A : Ideal (R k)} {S : Finset V} {r s : Frac k}
    (hr : Loc A S r) (hs : Loc A S s) : Loc A S (r+s) := by
  simpa using locSub hr (locSub (locZero A S) hs)

lemma dvdD_iff (a : Exp) (p : R k) : D a ∣ p ↔ ∀ b ∈ p.support, a ≤ b := by
  constructor
  · rintro ⟨q,rfl⟩ b hb
    have hb' := support_mul (D a : R k) q hb
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp hb'
    have hia : a = i := by simpa [D, support_monomial] using hi
    subst i
    exact le_self_add
  · intro h
    calc
      D a ∣ ∑ b ∈ p.support, monomial b (coeff b p) :=
        Finset.dvd_sum fun b hb => (monomial_dvd_monomial).2 ⟨Or.inr (h b hb),one_dvd _⟩
      _ = p := support_sum_monomial_coeff p

noncomputable def pick (N : ℕ) (a : Exp) : V :=
  if h : ∃ i : V, N ≤ a i then h.choose else 0
lemma pick_le {N : ℕ} {a : Exp} (h : ∃ i : V, N ≤ a i) : N ≤ a (pick N a) := by
  simpa [pick, h] using h.choose_spec

noncomputable def contr (N : ℕ) (p : V → R k) : R k :=
  ∑ i, AddMonoidAlgebra.ofCoeff ((AddMonoidAlgebra.coeff (p i)).filter (fun a => pick N a = i))
lemma coeff_contr (N : ℕ) (p : V → R k) (a : Exp) :
    coeff a (contr N p) = coeff a (p (pick N a)) := by
  classical
  rw [contr, coeff_sum, Finset.sum_eq_single (pick N a)]
  · change (AddMonoidAlgebra.coeff (p (pick N a))).filter _ a = _
    simp
    rfl
  · intro j hj hj'
    change (AddMonoidAlgebra.coeff (p j)).filter _ a = _
    simp [Ne.symm hj']
  · simp

lemma contr_dvd (N : ℕ) (S : Finset V) (p : V → R k)
    (hs : ∀ i, insert i S ≠ Finset.univ)
    (hp : ∀ i, D (E (Finset.univ \ insert i S) N) ∣ p i) :
    D (E (Finset.univ \ S) N) ∣ contr N p := by
  rw [dvdD_iff]
  intro a ha w
  rw [mem_support_iff, coeff_contr] at ha
  have hp' := (dvdD_iff _ _).1 (hp (pick N a)) a (mem_support_iff.mpr ha)
  have hex : ∃ i : V, N ≤ a i := by
    obtain ⟨i,hi⟩ : ∃ i : V, i ∉ insert (pick N a) S := by
      by_contra! hh
      exact hs _ (Finset.eq_univ_of_forall hh)
    exact ⟨i, by simpa [hi] using hp' i⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · by_cases hw' : w = pick N a
    · subst w
      simpa [hw] using pick_le hex
    · simpa [hw, hw'] using hp' w

lemma uniform {T : Type*} [Fintype T] (S : T → Finset V) (r : T → Frac k)
    (h : ∀ t, Loc ⊤ (S t) (r t)) :
    ∃ (N : ℕ) (p : T → R k), ∀ t,
      D (E (Finset.univ \ S t) N) ∣ p t ∧ r t * φ (D (E Finset.univ N)) = φ (p t) := by
  classical
  choose m q hq he using h
  let N := Finset.univ.sup m
  have hh (t : T) : m t ≤ N := Finset.le_sup (Finset.mem_univ t)
  choose q' hq' he' using fun t => normalize (hq t) (he t) N (hh t)
  refine ⟨N, fun t => D (E (Finset.univ \ S t) N) * q' t, fun t => ⟨dvd_mul_right ..,?_⟩⟩
  rw [← E_split (S t), D_add, map_mul, map_mul]
  linear_combination φ (D (E (Finset.univ \ S t) N)) * he' t

lemma uniformBack (S : Finset V) (N : ℕ) (p : R k)
    (hp : D (E (Finset.univ \ S) N) ∣ p) :
    Loc ⊤ S (φ p / φ (D (E Finset.univ N))) := by
  obtain ⟨q,rfl⟩ := hp
  refine ⟨N,q,by simp,?_⟩
  rw [← E_split S, D_add, map_mul, map_mul]
  field_simp [φD_ne]

abbrev Edge (k : Type*) [Field k] := V → V → Frac k
abbrev Face (k : Type*) [Field k] := V → V → V → Frac k

def SplitOne (A : Ideal (R k)) : Prop :=
  ∀ r : Edge k, (∀ i j, Loc A {i,j} (r i j)) →
    (∀ i j l, r i j + r j l = r i l) →
    ∃ b : V → Frac k, (∀ i, Loc A {i} (b i)) ∧ ∀ i j, b i - b j = r i j

lemma small (i j l : V) : ({i,j,l} : Finset V) ≠ Finset.univ := by
  intro h
  have h₂ := Finset.card_insert_le i ({j,l} : Finset V)
  have h₁ := Finset.card_insert_le j ({l} : Finset V)
  rw [h] at h₂
  simp at h₁ h₂
  omega

lemma splitTop : SplitOne (⊤ : Ideal (R k)) := by
  intro r hr hc
  obtain ⟨N,p,hp⟩ := uniform (fun ij : V × V => {ij.1,ij.2}) (fun ij => r ij.1 ij.2)
    (fun ij => hr ij.1 ij.2)
  let den : Frac k := φ (D (E Finset.univ N))
  have hd : den ≠ 0 := φD_ne (E Finset.univ N)
  have he (i j : V) : φ (p (i,j)) = r i j * den := (hp (i,j)).2.symm
  have hpc (i j l : V) : p (i,l) - p (j,l) = p (i,j) := by
    apply inj
    rw [map_sub,he,he,he]
    linear_combination -den * hc i j l
  let q (i : V) := contr N fun l => p (i,l)
  refine ⟨fun i => φ (q i) / den, ?_, ?_⟩
  · intro i
    apply uniformBack
    refine contr_dvd _ _ _ (fun l h => small l i i (by simpa using h)) ?_
    intro l
    simpa [Finset.pair_comm] using (hp (i,l)).1
  · intro i j
    have h : q i - q j = p (i,j) := by
      ext a
      simpa only [MvPolynomial.coeff_sub, q,coeff_contr] using congrArg (coeff a) (hpc i j (pick N a))
    change φ (q i) / den - φ (q j) / den = _
    rw [← sub_div,← map_sub,h,he,mul_div_cancel_right₀ _ hd]

set_option maxHeartbeats 1000000 in
lemma splitTwo (r : Face k) (hr : ∀ i j l, Loc ⊤ {i,j,l} (r i j l))
    (hc : ∀ i j l w, r j l w - r i l w + r i j w = r i j l) :
    ∃ b : Edge k, (∀ i j, Loc ⊤ {i,j} (b i j)) ∧
      ∀ i j l, b j l - b i l + b i j = r i j l := by
  obtain ⟨N,p,hp⟩ := uniform (fun ijl : V × V × V => {ijl.1,ijl.2.1,ijl.2.2})
    (fun ijl => r ijl.1 ijl.2.1 ijl.2.2) (fun ijl => hr ijl.1 ijl.2.1 ijl.2.2)
  let den : Frac k := φ (D (E Finset.univ N))
  have hd : den ≠ 0 := φD_ne (E Finset.univ N)
  have he (i j l : V) : φ (p (i,j,l)) = r i j l * den := (hp (i,j,l)).2.symm
  have hpc (i j l w : V) : p (j,l,w) - p (i,l,w) + p (i,j,w) = p (i,j,l) := by
    apply inj
    rw [map_add,map_sub,he,he,he,he]
    linear_combination den * hc i j l w
  let q (i j : V) := contr N fun w => p (i,j,w)
  refine ⟨fun i j => φ (q i j) / den, ?_, ?_⟩
  · intro i j
    apply uniformBack
    refine contr_dvd _ _ _ (fun l => small l i j) ?_
    intro l
    have he' : insert l ({i,j} : Finset V) = {i,j,l} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [he']
    exact (hp (i,j,l)).1
  · intro i j l
    have h : q j l - q i l + q i j = p (i,j,l) := by
      ext a
      simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, q,coeff_contr] using congrArg (coeff a) (hpc i j l (pick N a))
    change φ (q j l) / den - φ (q i l) / den + φ (q i j) / den = _
    rw [← sub_div, ← add_div, ← map_sub, ← map_add,h,he,mul_div_cancel_right₀ _ hd]

lemma polynomial {r : Frac k} (hr : ∀ i : V, Loc ⊤ {i} r) : ∃ p : R k, r = φ p := by
  obtain ⟨N,p,hp⟩ := uniform (fun i : V => {i}) (fun _ => r) hr
  have he (i : V) : p 0 = p i := inj ((hp 0).2.symm.trans (hp i).2)
  have h : D (E Finset.univ N) ∣ p 0 := by
    rw [dvdD_iff]
    intro a ha w
    obtain ⟨i,hi⟩ := exists_ne w
    have hh := (dvdD_iff _ _).1 (hp i).1 a (he i ▸ ha) w
    simpa [Ne.symm hi] using hh
  obtain ⟨q,hq⟩ := h
  refine ⟨q,mul_right_cancel₀ (φD_ne (E Finset.univ N)) ?_⟩
  rw [(hp 0).2,hq,map_mul,mul_comm]

lemma pair_mem (J : Ideal (R k)) (g h p : R k) :
    p ∈ Ideal.span ({g,h} : Set (R k)) * J ↔
    ∃ a b, a ∈ J ∧ b ∈ J ∧ p = g*a+h*b := by
  rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    exact ⟨a,b,ha,hb,rfl⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨_,Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ha,
      _,Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb,rfl⟩

lemma locPair (J : Ideal (R k)) (g h : R k) (S : Finset V) (r : Frac k) :
    Loc (Ideal.span ({g,h} : Set (R k)) * J) S r ↔
    ∃ a b, Loc J S a ∧ Loc J S b ∧ r = φ g*a+φ h*b := by
  constructor
  · rintro ⟨m,p,hp,he⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := (pair_mem ..).mp hp
    have hn : φ (D (k := k) (E S m)) ≠ 0 := φD_ne _
    refine ⟨φ a / φ (D (E S m)),φ b / φ (D (E S m)),
      ⟨m,a,ha,div_mul_cancel₀ _ hn⟩, ⟨m,b,hb,div_mul_cancel₀ _ hn⟩,?_⟩
    apply mul_right_cancel₀ hn
    rw [he,map_add,map_mul,map_mul,add_mul, mul_assoc, mul_assoc,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
  · rintro ⟨a,b,⟨n,p,hp,ha⟩,⟨m,q,hq,hb⟩,rfl⟩
    obtain ⟨p',hp',ha'⟩ := normalize hp ha (max n m) (le_max_left ..)
    obtain ⟨q',hq',hb'⟩ := normalize hq hb (max n m) (le_max_right ..)
    refine ⟨max n m,g*p'+h*q',(pair_mem ..).mpr ⟨p',q',hp',hq',rfl⟩,?_⟩
    simp only [map_add,map_mul,add_mul,mul_assoc,ha',hb']

lemma locScale (J : Ideal (R k)) {d : R k} (hd : d ≠ 0) (S : Finset V) (r : Frac k) :
    Loc (Ideal.span {d} * J) S (φ d * r) ↔ Loc J S r := by
  constructor
  · rintro ⟨m,p,hp,he⟩
    obtain ⟨q,hq,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
    refine ⟨m,q,hq,mul_left_cancel₀ (φne hd) ?_⟩
    simpa only [mul_assoc,map_mul] using he
  · rintro ⟨m,q,hq,he⟩
    exact ⟨m,d*q,Ideal.mem_span_singleton_mul.mpr ⟨q,hq,rfl⟩,by rw [mul_assoc,he,map_mul]⟩

lemma locMul (J : Ideal (R k)) (g : R k) (hg : g ∈ J) (S : Finset V) {t : Frac k}
    (ht : Loc ⊤ S t) : Loc J S (φ g * t) := by
  obtain ⟨m,q,hq,he⟩ := ht
  exact ⟨m,g*q,Ideal.mul_mem_right _ _ hg,by rw [mul_assoc,he,map_mul]⟩

lemma syzygy {g h : R k} (hg : g ≠ 0) (hh : IsRelPrime g h) (S : Finset V)
    {a b : Frac k} (ha : Loc ⊤ S a) (hb : Loc ⊤ S b) (he : φ g*a+φ h*b=0) :
    ∃ c, Loc ⊤ S c ∧ a = -(φ h)*c ∧ b = φ g*c := by
  obtain ⟨n,p,hp,ha⟩ := ha
  obtain ⟨m,q,hq,hb⟩ := hb
  obtain ⟨p',hp',ha'⟩ := normalize hp ha (max n m) (le_max_left ..)
  obtain ⟨q',hq',hb'⟩ := normalize hq hb (max n m) (le_max_right ..)
  have hz : g * p' + h * q' = 0 := by
    apply inj
    rw [map_add,map_mul,map_mul,map_zero,←ha',←hb']
    linear_combination (φ (D (E S (max n m)))) * he
  have hz' : h*q' = g*(-p') := by linear_combination hz
  have hdvd : g ∣ q' := hh.dvd_of_dvd_mul_left (hz' ▸ dvd_mul_right g (-p'))
  obtain ⟨c,hc⟩ := hdvd
  have hd : φ (D (k := k) (E S (max n m))) ≠ 0 := φD_ne _
  let x : Frac k := φ c / φ (D (E S (max n m)))
  have hx : x * φ (D (E S (max n m))) = φ c := div_mul_cancel₀ _ hd
  have hb'': b = φ g*x := by
    apply mul_right_cancel₀ hd
    rw [mul_assoc,hx,hb',hc,map_mul]
  refine ⟨x,⟨max n m,c,by simp,hx⟩,?_,hb''⟩
  apply mul_left_cancel₀ (φne hg)
  rw [hb''] at he
  linear_combination he

lemma splitScale {J : Ideal (R k)} (hJ : SplitOne J) {d : R k} (hd : d ≠ 0) :
    SplitOne (Ideal.span {d} * J) := by
  intro r hr hc
  have hφ := φne hd
  have he (i j : V) : φ d * (r i j / φ d) = r i j := by rw [mul_comm,div_mul_cancel₀ _ hφ]
  obtain ⟨b,hb,hδ⟩ := hJ (fun i j => r i j / φ d)
    (fun i j => (locScale J hd _ _).mp (by rw [he]; exact hr i j))
    (fun i j l => by rw [← add_div,hc])
  refine ⟨fun i => φ d * b i, fun i => (locScale J hd _ _).mpr (hb i), ?_⟩
  intro i j
  change φ d * b i - φ d * b j = _
  rw [← mul_sub,hδ,he]

set_option maxHeartbeats 1200000 in
lemma splitPair {J : Ideal (R k)} (hJ : SplitOne J) {g h : R k} (hg : g ≠ 0)
    (hrel : IsRelPrime g h) (hgJ : g ∈ J) (hhJ : h ∈ J) :
    SplitOne (Ideal.span ({g,h} : Set (R k)) * J) := by
  intro r hr hc
  choose a b ha hb he using fun i j => (locPair J g h _ _).mp (hr i j)
  have ht (f : Edge k) (hf : ∀ i j, Loc J {i,j} (f i j)) (i j l : V) :
      Loc ⊤ {i,j,l} (f i j + f j l - f i l) := by
    apply locSub (locAdd (locMono le_top ?_ (hf i j)) (locMono le_top ?_ (hf j l))) (locMono le_top ?_ (hf i l)) <;>
      simp [Finset.insert_subset]
  have hy (i j l : V) : φ g * (a i j + a j l - a i l) + φ h * (b i j + b j l - b i l) = 0 := by
    linear_combination -he i j - he j l + he i l + hc i j l
  choose c hcl hca hcb using fun i j l => syzygy hg hrel _ (ht a ha i j l) (ht b hb i j l) (hy i j l)
  have hcc (i j l w : V) : c j l w - c i l w + c i j w = c i j l := by
    apply mul_left_cancel₀ (φne hg)
    linear_combination -hcb j l w + hcb i l w - hcb i j w + hcb i j l
  obtain ⟨z,hz,hzδ⟩ := splitTwo c hcl hcc
  let a' (i j : V) := a i j + φ h * z i j
  let b' (i j : V) := b i j - φ g * z i j
  have hδa (i j l : V) : a' i j + a' j l = a' i l := by
    dsimp [a']
    linear_combination hca i j l + φ h * hzδ i j l
  have hδb (i j l : V) : b' i j + b' j l = b' i l := by
    dsimp [b']
    linear_combination hcb i j l - φ g * hzδ i j l
  obtain ⟨u,hu,huδ⟩ := hJ a' (fun i j => locAdd (ha i j) (locMul J h hhJ _ (hz i j))) hδa
  obtain ⟨v,hv,hvδ⟩ := hJ b' (fun i j => locSub (hb i j) (locMul J g hgJ _ (hz i j))) hδb
  refine ⟨fun i => φ g * u i + φ h * v i, fun i => (locPair J g h _ _).mpr ⟨_,_,hu i,hv i,rfl⟩, ?_⟩
  intro i j
  have ha' := huδ i j
  have hb' := hvδ i j
  dsimp [a',b'] at ha' hb'
  dsimp
  linear_combination φ g * ha' + φ h * hb' - he i j

lemma factor_pair (g h : R k) (hg : g ≠ 0) :
    ∃ d p q, d ≠ 0 ∧ p ≠ 0 ∧ IsRelPrime p q ∧ g = d*p ∧ h = d*q := by
  letI := UniqueFactorizationMonoid.toGCDMonoid (R k)
  let d := gcd g h
  obtain ⟨p,hp⟩ : d ∣ g := gcd_dvd_left ..
  obtain ⟨q,hq⟩ : d ∣ h := gcd_dvd_right ..
  have hd : d ≠ 0 := by intro z; apply hg; simp [hp,z]
  have hp0 : p ≠ 0 := by intro z; apply hg; simp [hp,z]
  refine ⟨d,p,q,hd,hp0,?_,hp,hq⟩
  intro f hfp hfq
  have hh : d*f ∣ d := dvd_gcd (hp ▸ mul_dvd_mul_left d hfp) (hq ▸ mul_dvd_mul_left d hfq)
  obtain ⟨u,hu⟩ := hh
  have hfu : 1 = f*u := mul_left_cancel₀ hd (by simpa [mul_assoc] using hu)
  exact isUnit_of_dvd_one ⟨u,hfu⟩

lemma prime_sub_span (J : Ideal (R k)) (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) {w : R k}
    (hw : Prime w) (h : J ≤ Ideal.span {w}) : J = Ideal.span {w} := by
  obtain ⟨p,hp,hp'⟩ := hJ.exists_mem_prime_of_ne_bot hJ0
  have hh : w ∣ p := Ideal.mem_span_singleton.mp (h hp)
  have ha : Associated w p := hw.irreducible.associated_of_dvd hp'.irreducible hh
  exact le_antisymm h (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (J.mem_of_dvd ha.dvd_dvd.2 hp)))

lemma inf_sub_prime (J H : Ideal (R k)) (P : Ideal (R k)) (hP : P.IsPrime)
    (h : J ⊓ H ≤ P) : J ≤ P ∨ H ≤ P := by
  by_cases hJ : J ≤ P
  · exact Or.inl hJ
  · right
    obtain ⟨p,hp,hp'⟩ := SetLike.not_le_iff_exists.mp hJ
    intro q hq
    have he : p*q ∈ J ⊓ H := ⟨Ideal.mul_mem_right _ _ hp,Ideal.mul_mem_left _ _ hq⟩
    exact (hP.mem_or_mem (h he)).resolve_left hp'

lemma prime_factor (J : Ideal (R k)) (hJ : J.IsPrime) {d : R k} (hd : d ≠ 0) (h : d ∈ J) :
    ∃ w ∈ J, Prime w ∧ w ∣ d := by
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ u hu => exact (hJ.ne_top (J.eq_top_of_isUnit_mem h hu)).elim
  | h₃ a p ha hp ih =>
    rcases hJ.mem_or_mem h with hpJ | haJ
    · exact ⟨p,hpJ,hp,dvd_mul_right ..⟩
    · obtain ⟨w,hw,hw',hwd⟩ := ih ha haJ
      exact ⟨w,hw,hw',dvd_mul_of_dvd_right hwd _⟩

lemma scale_pair (d p q : R k) : Ideal.span ({d*p,d*q} : Set (R k)) =
    Ideal.span {d} * Ideal.span ({p,q} : Set (R k)) := by
  rw [Ideal.span_insert (d*p), Ideal.span_insert p, Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton]

lemma exists_pair (J : Ideal (R k)) (hJ : GeneratedByTwoForms J) (h0 : J ≠ ⊥) :
    ∃ g h : R k, g ≠ 0 ∧ J = Ideal.span ({g,h} : Set (R k)) := by
  obtain ⟨g,h,_,_,_,_,_,_,hh⟩ := hJ
  by_cases hg : g = 0
  · have hh0 : h ≠ 0 := by
      intro hz
      apply h0
      simp [hh,hg,hz]
    exact ⟨h,g,hh0,by rw [hh,Set.pair_comm]⟩
  · exact ⟨g,h,hg,hh⟩

lemma splitGenerated (J : Ideal (R k)) (h0 : J ≠ ⊥) (hJ : GeneratedByTwoForms J) : SplitOne J := by
  obtain ⟨g,h,hg,rfl⟩ := exists_pair J hJ h0
  obtain ⟨d,p,q,hd,hp,hrel,rfl,rfl⟩ := factor_pair g h hg
  rw [scale_pair]
  apply splitScale _ hd
  have hh := splitPair (splitTop (k := k)) hp hrel (by simp) (by simp)
  simpa using hh

lemma nzIdeal {J : Ideal (R k)} {F : R k} (hF : F ≠ 0) (h : F ∈ J) : J ≠ ⊥ := by
  intro hz
  exact hF (by simpa [hz] using h)

set_option maxHeartbeats 3000000 in
lemma splitProduct (J H : Ideal (R k)) (hJ : J.IsPrime) (hH : H.IsPrime)
    {F : R k} (hF : F ≠ 0) (hFJ : F ∈ J) (hFH : F ∈ H)
    (hJgen : GeneratedByTwoForms J) (hIgen : GeneratedByTwoForms (J ⊓ H)) :
    SplitOne ((J ⊓ H) * J) := by
  have hJ0 := nzIdeal hF hFJ
  have hH0 := nzIdeal hF hFH
  have hI0 := nzIdeal hF (show F ∈ J ⊓ H from ⟨hFJ,hFH⟩)
  have hSJ := splitGenerated J hJ0 hJgen
  have hSI := splitGenerated (J ⊓ H) hI0 hIgen
  obtain ⟨g,h,hg,he⟩ := exists_pair (J ⊓ H) hIgen hI0
  obtain ⟨d,p,q,hd,hp,hrel,hgp,hhq⟩ := factor_pair g h hg
  have he' : J ⊓ H = Ideal.span {d} * Ideal.span ({p,q} : Set (R k)) := by
    rw [he,hgp,hhq,scale_pair]
  by_cases hdJ : d ∈ J
  · obtain ⟨w,hwJ,hw,hwd⟩ := prime_factor J hJ hd hdJ
    have hI : J ⊓ H ≤ Ideal.span {w} := by
      rw [he']
      exact Ideal.mul_le_left.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr hwd)))
    rcases inf_sub_prime J H _ (Ideal.isPrime_span_singleton_of_prime hw) hI with h | h
    · have eqJ := prime_sub_span J hJ hJ0 hw h
      have ht := splitScale hSI hw.ne_zero
      rw [← eqJ] at ht
      rwa [Ideal.mul_comm]
    · have eqH := prime_sub_span H hH hH0 hw h
      have hHJ : H ≤ J := by
        rw [eqH]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hwJ)
      have ht := splitScale hSJ hw.ne_zero
      rw [← eqH] at ht
      rwa [inf_eq_right.mpr hHJ]
  · have hpJ : p ∈ J := by
      apply (hJ.mem_or_mem ?_).resolve_left hdJ
      rw [← hgp]
      apply (inf_le_left : J ⊓ H ≤ J)
      rw [he]
      exact Ideal.subset_span (by simp)
    have hqJ : q ∈ J := by
      apply (hJ.mem_or_mem ?_).resolve_left hdJ
      rw [← hhq]
      apply (inf_le_left : J ⊓ H ≤ J)
      rw [he]
      exact Ideal.subset_span (by simp)
    rw [he',mul_assoc]
    exact splitScale (splitPair hSJ hp hrel hpJ hqJ) hd

lemma fromChart {A : Ideal (R k)} {n : ℤ} {i : V} {r : Frac k}
    (hr : OnChart A n i r) : Loc A {i} r := by
  obtain ⟨m,d,p,hp,hd,hn,hr⟩ := hr
  exact ⟨m,p,hp,by simpa [E_single, ← xpow, map_pow] using hr⟩

lemma fromOverlap {A : Ideal (R k)} {n : ℤ} {i j : V} {r : Frac k}
    (hr : OnOverlap A n i j r) : Loc A {i,j} r := by
  obtain ⟨m,d,p,hp,hd,hn,hr⟩ := hr
  by_cases h : i=j
  · subst j
    refine ⟨m+m,p,hp,?_⟩
    rw [show ({i,i} : Finset V) = {i} by simp, E_single, ← xpow, map_pow, pow_add]
    simpa only [map_mul,mul_pow] using hr
  · refine ⟨m,p,hp,?_⟩
    simpa [E_pair _ _ h,D_add,← xpow, map_mul,mul_pow,map_pow] using hr

noncomputable abbrev G : ℕ → Submodule k (R k) := homogeneousSubmodule _ _
noncomputable instance : GradedAlgebra (G (k := k)) := MvPolynomial.gradedAlgebra

noncomputable def part (m : ℤ) (p : R k) : R k :=
  if 0 ≤ m then DirectSum.decompose (G (k := k)) p m.toNat else 0
lemma part_mem {J : Ideal (R k)} (hJ : J.IsHomogeneous G) {p : R k} (hp : p ∈ J) (m : ℤ) :
    part m p ∈ J := by
  unfold part
  split
  · exact hJ _ hp
  · exact J.zero_mem
lemma part_hom {p : R k} {m : ℤ} : (part m p).IsHomogeneous m.toNat := by
  unfold part
  split
  · exact (DirectSum.decompose (G (k := k)) p m.toNat).property
  · exact isHomogeneous_zero _ _ _
lemma part_self {p : R k} {d : ℕ} (h : p.IsHomogeneous d) : part (d : ℤ) p = p := by
  simp [part, DirectSum.decompose_of_mem G (show p ∈ G d from h)]
lemma part_sub (m : ℤ) (p q : R k) : part m (p-q) = part m p - part m q := by
  by_cases hm : 0 ≤ m <;> simp [part,hm]
lemma part_mul {p q : R k} {i : ℕ} (hp : p.IsHomogeneous i) (m : ℤ) :
    part (m + i) (p * q) = p * part m q := by
  by_cases hm : 0 ≤ m
  · have hmi : 0 ≤ m+(i : ℤ) := by positivity
    have hz : (m + (i : ℤ)).toNat = i + m.toNat := by omega
    simp only [part, hm,hmi,if_true]
    rw [hz]
    exact DirectSum.coe_decompose_mul_add_of_left_mem G (show p ∈ G i from hp)
  · by_cases hmi : 0 ≤ m + (i : ℤ)
    · simp only [part, hm,hmi,if_true,if_false,mul_zero]
      exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le G (show p ∈ G i from hp) (by omega)
    · simp [part,hm,hmi]

lemma intHom {p : R k} {d : ℕ} (h : p.IsHomogeneous d) {m : ℤ} (hm : (d : ℤ) = m) : part m p = p := by
  rw [← hm]; exact part_self h

lemma powX_hom (i : V) (m : ℕ) : ((X i : R k)^m).IsHomogeneous m := by
  simpa using (isHomogeneous_X (R := k) i).pow m

lemma locChartPart {A B : Ideal (R k)} (hA : A.IsHomogeneous G) {n : ℤ} {i : V} {t : Frac k} {p : R k}
    (ht : OnChart B n i t) (hl : Loc A {i} (φ p-t)) :
    OnChart A n i (φ (part n p)-t) := by
  obtain ⟨m,d,t0,ht0,hd,hn,he⟩ := ht
  obtain ⟨l,q,hq,hql⟩ := hl
  rw [E_single, ← xpow, map_pow] at hql
  let M := max m l + (-n).toNat
  have hm : m ≤ M := by dsimp [M]; omega
  have hl : l ≤ M := by dsimp [M]; omega
  have hnM : 0 ≤ n + (M : ℤ) := by dsimp [M]; omega
  have heM : t * φ (X i) ^ M = φ ((X i)^(M-m)*t0) := by
    have hpow : φ (X i : R k) ^ M = φ (X i) ^ m * φ (X i) ^ (M-m) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    rw [hpow,← mul_assoc,he,map_mul,map_pow,mul_comm]
  let qM := (X i)^(M-l)*q
  have hqM : qM ∈ A := Ideal.mul_mem_left _ _ hq
  have hqM' : (φ p-t) * φ (X i) ^ M = φ qM := by
    have hpow : φ (X i : R k) ^ M = φ (X i) ^ l * φ (X i) ^ (M-l) := by
      rw [← pow_add, Nat.add_sub_of_le hl]
    change (φ p-t) * φ (X i) ^ M = φ ((X i)^(M-l)*q)
    rw [hpow,← mul_assoc,hql,map_mul,map_pow,mul_comm]
  have hpoly : (X i)^M*p - (X i)^(M-m)*t0 = qM := by
    apply inj
    rw [map_sub,map_mul,map_pow,←heM,←hqM',sub_mul,mul_comm (φ (X i : R k) ^ M)]
  have hh : ((X i)^(M-m)*t0).IsHomogeneous ((M-m)+d) := (powX_hom i _).mul hd
  have hφ : part (n+M) qM = (X i)^M*part n p - (X i)^(M-m)*t0 := by
    rw [← hpoly,part_sub,part_mul (powX_hom i M),intHom hh (by simp at hn; omega)]
  exact ⟨M,(n+M).toNat,part (n+M) qM,part_mem hA hqM _,part_hom,
    by simpa using Int.toNat_of_nonneg hnM,
    by rw [hφ,map_sub,map_mul,map_pow,← heM,sub_mul,mul_comm (φ (X i : R k) ^ M)]⟩

lemma addLoc {A : Ideal (R k)} {f : R k} {e : ℕ} {n : ℤ}
    (hf : f.IsHomogeneous e) {r s : Frac k}
    (hr : LocalDegree A f e n r) (hs : LocalDegree A f e n s) :
    LocalDegree A f e n (r - s) := by
  obtain ⟨m,d,p,hp,hd,hn,hr⟩ := hr
  obtain ⟨l,c,q,hq,hc,hz,hs⟩ := hs
  refine ⟨m+l, d+e*l, p*f^l-q*f^m, A.sub_mem (Ideal.mul_mem_right _ _ hp)
    (Ideal.mul_mem_right _ _ hq), ?_, ?_, ?_⟩
  · have he : d + e*l = c + e*m := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [hn,hz]
      ring
    exact (hd.mul (hf.pow l)).sub (he ▸ hc.mul (hf.pow m))
  · push_cast
    rw [hn]
    ring
  · simp only [map_sub, map_mul, map_pow, pow_add]
    linear_combination (φ f)^l * hr - (φ f)^m * hs

lemma monoLoc {A B : Ideal (R k)} (h : A ≤ B) {f : R k} {e : ℕ} {n : ℤ} {r : Frac k}
    (hr : LocalDegree A f e n r) : LocalDegree B f e n r := by
  obtain ⟨m,d,p,hp,h₁,h₂,h₃⟩ := hr
  exact ⟨m,d,p,h hp,h₁,h₂,h₃⟩

lemma zeroLoc (A : Ideal (R k)) (f : R k) (e : ℕ) (he : 0 < e) (n : ℤ) :
    LocalDegree A f e n 0 := by
  let m := (-n).toNat
  have h : 0 ≤ n + (e : ℤ) * (m : ℤ) := by
    have h₁ : (m : ℤ) ≤ e * (m : ℤ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast he)
    dsimp [m] at *
    omega
  exact ⟨m,_,0,A.zero_mem,isHomogeneous_zero _ _ _, Int.toNat_of_nonneg h, by simp⟩

lemma equiv (I K L : Ideal (R k)) (n : ℤ) (hLI : L ≤ I) :
    RestrictionSurjective I K L n ↔ CechInjectivityCondition I K L n := by
  constructor
  · intro h a ha hh
    obtain ⟨s, hs, hb⟩ := h a ⟨ha,hh⟩
    refine ⟨fun i => a i - s i, ?_, ?_⟩
    · intro i
      have h0 : OnChart L n i 0 := zeroLoc _ _ 1 (by decide) _
      have he : a i - s i = 0 - (s i - a i) := by ring
      change OnChart L n i (a i - s i)
      rw [he]
      exact addLoc (isHomogeneous_X (R := k) i) h0 (hb i)
    · intro i j
      convert hs.2 i j using 1 <;> ring
  · intro h a ha
    obtain ⟨b,hb,hc⟩ := h a ha.1 ha.2
    refine ⟨fun i => a i - b i, ⟨?_,?_⟩, ?_⟩
    · intro i
      exact addLoc (isHomogeneous_X (R := k) i) (ha.1 i) (monoLoc hLI (hb i))
    · intro i j
      convert hc i j using 1 <;> ring
    · intro i
      have h0 : OnChart L n i 0 := zeroLoc _ _ 1 (by decide) _
      have he : a i - b i - a i = 0 - b i := by ring
      change OnChart L n i (a i - b i - a i)
      rw [he]
      exact addLoc (isHomogeneous_X (R := k) i) h0 (hb i)

lemma liftOfSplit (I K L : Ideal (R k)) (n : ℤ) (hI : I.IsHomogeneous G)
    (hL : L.IsHomogeneous G) (hLI : L ≤ I) (hS : SplitOne L) : RestrictionSurjective I K L n := by
  intro t ht
  obtain ⟨b,hb,he⟩ := hS (fun i j => t i - t j) (fun i j => fromOverlap (ht.2 i j)) (by intros; ring)
  let r := t 0 - b 0
  have hr (i : V) : r = t i - b i := by
    dsimp [r]
    linear_combination he i 0
  have hloc (i : V) : Loc I {i} r := by
    rw [hr i]
    exact locSub (fromChart (ht.1 i)) (locMono hLI (by simp) (hb i))
  obtain ⟨p,hp⟩ := polynomial (fun i => locMono le_top (by simp) (hloc i))
  refine ⟨fun _ => φ (part n p),⟨?_,?_⟩,?_⟩
  · intro i
    have hz : OnChart I n i 0 := zeroLoc _ _ 1 (by decide) _
    have hh : Loc I {i} (φ p - 0) := by simpa only [sub_zero,← hp] using hloc i
    simpa only [sub_zero] using locChartPart hI hz hh
  · intro i j
    have hz : OnOverlap K n i j 0 := zeroLoc _ _ 2 (by decide) _
    simpa only [sub_self] using hz
  · intro i
    apply locChartPart hL (ht.1 i)
    rw [← hp,hr i]
    have he' : t i - b i - t i = 0 - b i := by ring
    rw [he']
    exact locSub (locZero _ _) (hb i)

end OMA.M142745

open OMA.S_mo_142745 OMA.M142745

theorem OMA.solution : type_of% @OMA.S_mo_142745.main := by
  intro k hk F J₁ J₂ n hF h1 h2 hF1 hF2 hc hg
  constructor
  · exact equiv _ _ _ _ Ideal.mul_le_left
  · intro hJ hI
    have hJ₁ : J₁.IsHomogeneous G := h1.2.1
    have hJ₂ : J₂.IsHomogeneous G := h2.2.1
    have hh := hJ₁.inf hJ₂
    exact liftOfSplit _ _ _ _ hh (hh.mul hJ₁) Ideal.mul_le_left
      (splitProduct J₁ J₂ h1.1 h2.1 hF.1 hF1 hF2 hJ hI)
