import OMAReductions.R_oeis_a384503_R1

/-!
Prime order for OEIS A384503. Index d is the first time p appears as a factor,
in the composite r*p. At this step every smaller positive multiple of r has
already occurred. The following term z is controlled by a different old prime s.

If z is coprime to r*p, the next selection from the controller r*p must be p.
If p divides z, then z=s*p, with all smaller multiples of s used. The next
two-back selection from s*p must be p. A larger prime could only be selected
between them, and then all positive integers below p had already occurred
before the first composite. This is H1.

Otherwise the only case permitting delay has r dividing z, p not dividing z,
and r*p < z < s*p. Hence z=r*s*t with r*t < p < s*t and r < s < p.
The immediately following selection is below p in a delayed run. H2 tests
the remaining finite histories in precisely this arithmetic range.
-/

namespace OMA.R_oeis_a384503_R1_H2_R1
open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1

lemma overlap {r a b : ℕ} (hr : r.Prime) (ha : 0 < a) (hra : r ∣ a) (hrb : r ∣ b) :
    1 < a.gcd b := hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd hra hrb))

lemma smaller_used {i j r v : ℕ} {t : List ℕ} (hr : r.Prime) (hi : 0 < i)
    (hc : i.gcd j = 1) (hri : r ∣ i) (hv : 0 < v) (hl : v < next (j::i::t)) (hrv : r ∣ v) :
    v ∈ j::i::t := by
  by_contra hn
  have hle := candidate_le (t := t) (j := j) (i := i)
    ⟨hv, hn, Or.inl ⟨hc,overlap hr hi hri hrv⟩⟩
  omega

lemma control_of_debut {i j r p : ℕ} {t : List ℕ} (hi : 1 < i)
    (hr : r.Prime) (hp : p.Prime) (fresh : ∀ v ∈ j::i::t, ¬ p ∣ v)
    (he : next (j::i::t) = r*p) : i.gcd j = 1 ∧ r ∣ i ∧ j.gcd (r*p) = 1 := by
  have hd : p ∣ next (j::i::t) := he ▸ dvd_mul_left p r
  obtain ⟨_,share,coprime⟩ := fresh_factor_step hi hp fresh hd
  have hcop : i.gcd j=1 := by
    by_contra hc
    have hpos := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hh := coprime (by omega)
    have hlt : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
    omega
  obtain ⟨s,_,hs,_,hse⟩ := share hcop
  have hsr : s=r := Nat.eq_of_mul_eq_mul_right hp.pos (hse.symm.trans he)
  subst s
  have hrij : r.Coprime j := Nat.Coprime.coprime_dvd_left hs hcop
  have hpj : p.Coprime j := hp.coprime_iff_not_dvd.mpr (fresh j (by simp))
  exact ⟨hcop,hs,hrij.symm.mul_right hpj.symm⟩

lemma old_factor_lt {d v p q : ℕ} (hv : v ∈ terms d) (hp : p.Prime) (hq : q.Prime)
    (fresh : ∀ x ∈ terms d, ¬p ∣ x) (hd : q ∣ v) : q < p := by
  rcases lt_trichotomy q p with h|h|h
  · exact h
  · exact (fresh v hv (h ▸ hd)).elim
  · obtain ⟨x,hx,hpx⟩ := factor_initial_segment d hq hp h ⟨v,hv,hd⟩
    exact (fresh x hx hpx).elim

lemma second_control {i j p r : ℕ} {t : List ℕ} (hi : 1 < i) (hj : 1 < j)
    (hp : p.Prime) (hr : r.Prime) (fresh : ∀ v ∈ j::i::t, ¬p ∣ v)
    (he : next (j::i::t) = r*p) :
    let z := next (r*p :: j :: i :: t)
    ∃ s : ℕ, s.Prime ∧ s ∣ j ∧ s ≠ r ∧ s ≠ p ∧ s ∣ z ∧ z ≤ s*p ∧
      (∀ v, 0 < v → v < z → s ∣ v → v ∈ r*p :: j :: i :: t) := by
  dsimp only
  obtain ⟨hij,hri,hcop⟩ := control_of_debut hi hr hp fresh he
  have hprod : 1 < r*p := by have := hr.one_lt; have := hp.one_lt; nlinarith
  let z := next (r*p :: j :: i :: t)
  have hz := next_valid (t := i::t) hprod hj
  have hg : 1 < j.gcd z := by
    rcases hz.2.2 with h | h
    · exact h.2
    · omega
  obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hsj := hd.trans (Nat.gcd_dvd_left _ _)
  have hsz := hd.trans (Nat.gcd_dvd_right _ _)
  have hsr : s ≠ r := by
    rintro rfl
    have := overlap hs (show 0 < i by omega) hri hsj
    omega
  have hsp : s ≠ p := by rintro rfl; exact fresh j (by simp) hsj
  have habsent : s*p ∉ r*p :: j :: i :: t := by
    intro hm
    rcases List.mem_cons.mp hm with heq | hm
    · exact hsr (Nat.eq_of_mul_eq_mul_right hp.pos heq)
    · exact fresh _ hm (dvd_mul_left _ _)
  have hb : z ≤ s*p := candidate_le (t := i::t) (j := r*p) (i := j)
    ⟨Nat.mul_pos hs.pos hp.pos,habsent, Or.inl ⟨hcop,overlap hs (by omega) hsj (dvd_mul_right s p)⟩⟩
  exact ⟨s,hs,hsj,hsr,hsp,hsz,hb,fun _ hv hl hd => smaller_used hs (by omega) hcop hsj hv hl hd⟩

lemma force_at_controller {j p r : ℕ} {t : List ℕ} (hj : 1 < j) (hp : p.Prime) (hr : r.Prime)
    (cop : (r*p).gcd j = 1) (free : p ∉ j::r*p::t)
    (sat : ∀ v, 0 < v → v < r*p → r ∣ v → v ∈ j::r*p::t) :
    next (j :: r*p :: t) = p := by
  let w := next (j :: r*p :: t)
  have hsmall : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
  have hi : 1 < r*p := hp.one_lt.trans hsmall
  have hn := next_valid (t := t) hj hi
  have hw : 0 < w := hn.1
  have bound : w ≤ p := candidate_le (j := j) (i := r*p) (t := t)
    ⟨hp.pos,free,Or.inl ⟨cop,overlap hp (by omega) (dvd_mul_left p r) (dvd_refl _)⟩⟩
  have hg : 1 < (r*p).gcd w := by
    rcases hn.2.2 with h | h
    · exact h.2
    · omega
  obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hsi := hsd.trans (Nat.gcd_dvd_left _ _)
  have hsw := hsd.trans (Nat.gcd_dvd_right _ _)
  rcases hs.dvd_mul.mp hsi with hsr | hsp
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr
    exact (hn.2.1 (sat w hw (by omega) hsw)).elim
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp
    exact le_antisymm bound (Nat.le_of_dvd hw hsw)

lemma crossing_factors {r s p z : ℕ} (hr : r.Prime) (hs : s.Prime) (hsr : s ≠ r)
    (hl : r*p < z) (hu : z ≤ s*p) (hrz : r ∣ z) (hsz : s ∣ z) (hpz : ¬p ∣ z) :
    ∃ t : ℕ, 0 < t ∧ z = r*s*t ∧ r*t < p ∧ p < s*t ∧ r < s := by
  have hd := ((Nat.coprime_primes hr hs).2 hsr.symm).mul_dvd_of_dvd_of_dvd hrz hsz
  obtain ⟨t,ht⟩ := hd
  have htpos : 0 < t := by
    by_contra! hn
    have : t=0 := by omega
    simp [this] at ht
    omega
  have hst : p < s*t := Nat.lt_of_mul_lt_mul_left (show r*p < r*(s*t) by rwa [ht, mul_assoc] at hl)
  have hrt : r*t ≤ p := Nat.le_of_mul_le_mul_left
    (show s*(r*t) ≤ s*p by calc s*(r*t) = z := by rw [ht]; ring
                                 _ ≤ _ := hu) hs.pos
  have hne : r*t ≠ p := by
    intro h
    apply hpz
    exact ⟨s,by rw [← h,ht]; ring⟩
  refine ⟨t,htpos,ht,lt_of_le_of_ne hrt hne,hst,?_⟩
  by_contra! hh
  have := Nat.mul_le_mul_right t hh
  omega

lemma covered_before_double {r s p w : ℕ} {L : List ℕ} (hr : r.Prime) (hs : s.Prime)
    (hp : p.Prime) (hval : next (s*p::r*p::L)=w) (hbig : p < w)
    (sat : ∀ v, 0<v → v<s*p → s∣v → v∈r*p::L) :
    ∀ v, 0<v → v<p → v∈L := by
  intro v hv hvp
  have hrp : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
  have hsp : p < s*p := by simpa using Nat.mul_lt_mul_of_pos_right hs.one_lt hp.pos
  by_cases hsv : s∣v
  · rcases List.mem_cons.mp (sat v hv (by omega) hsv) with h | h
    · omega
    · exact h
  by_contra hn
  have hpv : ¬p∣v := fun h => hvp.not_ge (Nat.le_of_dvd hv h)
  have hc : (s*p).Coprime v := (hs.coprime_iff_not_dvd.mpr hsv).mul_left (hp.coprime_iff_not_dvd.mpr hpv)
  have hf : v∉s*p::r*p::L := by
    simp only [List.mem_cons]
    rintro (h|h|h)
    · omega
    · omega
    · exact hn h
  have hh := overlap hp (a := r*p) (b := s*p) (by omega) (dvd_mul_left p r) (dvd_mul_left p s)
  have hle := candidate_le (i := r*p) (j := s*p) (t := L) ⟨hv,hf,Or.inr ⟨hh,hc⟩⟩
  omega

/-- The sole possible intervening prime after two consecutive first multiples of p.
When this happens, every positive integer below p has already occurred. -/
def H1 : Prop := ∀ d p r s : ℕ, p.Prime → r.Prime → s.Prime → r ≠ s → r < p → s < p →
    (∀ x ∈ terms d, ¬p ∣ x) → next (terms d) = r*p → next (terms (d+1)) = s*p →
    (∀ v : ℕ, 0<v → v<p → v∈terms d) → ¬ (next (terms (d+2))).Prime

/-- A delay beyond the second step requires two distinct old primes r < s < p
and an intermediate product with r t < p < s t. All tests use finite history. -/
def H2 : Prop := ∀ d l p r s t : ℕ, d+2<l → p.Prime → r.Prime → s.Prime →
    r<s → s<p → 0<t → r*t<p → p<s*t →
    (∀ x ∈ terms d, ¬p ∣ x) → next (terms d) = r*p →
    next (terms (d+1)) = r*s*t → next (terms (d+2)) < p →
    p∉terms l → (next (terms l)).Prime → next (terms l) ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a384503_R1.H2 := by
  intro doubleCase crossCase d l u p r hdl hlu hp hr _ fresh first last hprime
  obtain ⟨j,i,t,hist,hj,hi,old_one⟩ := histories_proper d
  have old : ∀ v ∈ j::i::t, ¬p ∣ v := hist ▸ fresh
  have initial : next (j::i::t) = r*p := hist ▸ first
  obtain ⟨hc,hri,hjrp⟩ := control_of_debut hi hr hp old initial
  let z := next (terms (d+1))
  let w := next (terms (d+2))
  have hist1 : terms (d+1) = r*p :: terms d := congrArg (fun v => v::terms d) first
  have hist2 : terms (d+2) = z :: r*p :: terms d := congrArg (fun L => z::L) hist1
  have zform : z = next (r*p::j::i::t) := by dsimp only [z]; rw [hist1,hist]
  have wform : w = next (z::r*p::terms d) := congrArg next hist2
  obtain ⟨s,hs,hsj,hsr,hsp,hsz,upper,sats⟩ := second_control hi hj hp hr old initial
  rw [← zform] at hsz upper sats
  have s_lt : s<p := old_factor_lt (v := j) (by rw [hist]; simp) hp hs fresh hsj
  have r_lt : r<p := old_factor_lt (v := i) (by rw [hist]; simp) hp hr fresh hri
  have zp : 1 < z := by
    have hpos := (next_valid (t := i::t) (j := r*p) (i := j) (by have := hr.one_lt; have := hp.one_lt; nlinarith) hj).1
    rw [← zform] at hpos
    exact hs.one_lt.trans_le (Nat.le_of_dvd hpos hsz)
  by_cases first_pos : l=d+1
  · subst l
    change z.Prime at hprime
    change z ≤ p
    exact (Nat.prime_dvd_prime_iff_eq hs hprime).mp hsz ▸ s_lt.le
  have late : d+2 ≤ l := by omega
  have free (k : ℕ) (hk : k ≤ u) : p ∉ terms k := by
    intro h
    exact next_unused u (last ▸ history_mem_mono hk h)
  have w_ne : w ≠ p := by
    intro h
    apply free (d+3) (by omega)
    rw [← h]
    exact List.mem_cons_self
  have rp_gt : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
  have satr (v : ℕ) (hv : 0<v) (hl : v<r*p) (hdv : r∣v) : v∈terms d := by
    rw [hist]
    exact smaller_used hr (by omega) hc hri hv (initial ▸ hl) hdv
  have shared : 1 < (r*p).gcd z := by
    by_contra! h
    have pos := Nat.gcd_pos_of_pos_right (r*p) (show 0<z by omega)
    have eqone : (r*p).gcd z=1 := by omega
    apply w_ne
    rw [wform]
    apply force_at_controller zp hp hr eqone (hist2 ▸ free (d+2) (by omega))
    intro v hv hl hdv
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (satr v hv hl hdv))
  have valid := next_valid (t := terms d) (j := z) (i := r*p) zp (hp.one_lt.trans rp_gt)
  rw [← wform] at valid
  have copZW : z.gcd w=1 := by
    rcases valid.2.2 with h|h
    · omega
    · exact h.2
  have wp : 1<w := by
    have pos := valid.1
    have hne : w≠1 := by
      intro e
      apply valid.2.1
      rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old_one)
    omega
  by_cases pz : p ∣ z
  · have spz := ((Nat.coprime_primes hs hp).2 hsp).mul_dvd_of_dvd_of_dvd hsz pz
    have eqz : z=s*p := Nat.le_antisymm upper (Nat.le_of_dvd (by omega) spz)
    by_cases mid : l=d+2
    · subst l
      change w.Prime at hprime
      by_contra! bad
      change p<w at bad
      have wc : next (s*p::r*p::terms d)=w := eqz ▸ wform.symm
      have sl : ∀ v, 0<v → v<s*p → s∣v → v∈r*p::terms d := by
        rw [hist,←eqz]
        exact sats
      have small := covered_before_double hr hs hp wc bad sl
      exact doubleCase d p r s hp hr hs hsr.symm r_lt s_lt fresh first eqz small hprime
    have hist3 : terms (d+3) = w::z::r*p::terms d := congrArg (fun L => w::L) hist2
    have hist3' : terms (d+3) = w::s*p::r*p::terms d := eqz ▸ hist3
    have pick : next (terms (d+3))=p := by
      rw [hist3']
      apply force_at_controller wp hp hs (eqz ▸ copZW) (hist3' ▸ free (d+3) (by omega))
      intro v hv hl hdv
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      rw [hist]
      exact sats v hv (eqz ▸ hl) hdv
    apply False.elim
    apply free (d+4) (by omega)
    rw [←pick]
    exact List.mem_cons_self
  have hrz : r ∣ z := by
    obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd shared.ne'
    have hqz := hqg.trans (Nat.gcd_dvd_right _ _)
    rcases hq.dvd_mul.mp (hqg.trans (Nat.gcd_dvd_left _ _)) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp h ▸ hqz
    · exact (pz ((Nat.prime_dvd_prime_iff_eq hq hp).mp h ▸ hqz)).elim
  have hhigh : r*p < z := by
    by_contra! hz
    by_cases heq : z = r*p
    · exact next_unused (d+1) (by change z∈terms (d+1); rw [heq,hist1]; exact List.mem_cons_self)
    · exact next_unused (d+1) (history_mem_mono (Nat.le_succ _) (satr z (by omega) (by omega) hrz))
  obtain ⟨v,hv,zeq,rv,vs,rs⟩ := crossing_factors hr hs hsr hhigh upper hrz hsz pz
  have zcop : z.gcd p=1 := (hp.coprime_iff_not_dvd.mpr pz).symm
  have wb : w≤p := wform ▸ candidate_le (j := z) (i := r*p) (t := terms d)
      ⟨hp.pos,hist2 ▸ free (d+2) (by omega),Or.inr ⟨shared,zcop⟩⟩
  by_cases mid : l=d+2
  · subst l
    exact wb
  exact crossCase d l p r s v (by omega) hp hr hs rs s_lt hv rv vs fresh first zeq
    (lt_of_le_of_ne wb w_ne) (free l hlu.le) hprime

end OMA.R_oeis_a384503_R1_H2_R1
