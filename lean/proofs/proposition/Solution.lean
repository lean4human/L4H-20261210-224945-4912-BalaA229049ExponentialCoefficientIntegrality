import Mathlib
import Target

private def bala4912A (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ∏ j ∈ Finset.range 6, (n + j * k).choose k

private def bala4912Term (n k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range 6, (n + j * k).choose k

private lemma bala4912_choose_mul_desc (m n k : ℕ) :
    (∏ i ∈ Finset.range k, (n + i + 1)) * (m + k).choose (n + k) =
      (∏ i ∈ Finset.range k, (m + i + 1)) * m.choose n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (n + k + 1) * (m + k + 1).choose (n + k + 1) =
        (m + k + 1) * (m + k).choose (n + k) := by
      have h := Nat.add_one_mul_choose_eq (m + k) (n + k)
      linarith
    calc
      (∏ x ∈ Finset.range k, (n + x + 1)) * (n + k + 1) * (m + (k + 1)).choose (n + (k + 1))
          = (∏ x ∈ Finset.range k, (n + x + 1)) * ((n + k + 1) * (m + k + 1).choose (n + k + 1)) := by
            rw [← Nat.add_assoc, ← Nat.add_assoc]; ring
      _ = (∏ x ∈ Finset.range k, (n + x + 1)) * ((m + k + 1) * (m + k).choose (n + k)) := by
            rw [hstep]
      _ = (m + k + 1) * ((∏ x ∈ Finset.range k, (n + x + 1)) * (m + k).choose (n + k)) := by
            ring
      _ = (m + k + 1) * ((∏ x ∈ Finset.range k, (m + x + 1)) * m.choose n) := by
            rw [ih]
      _ = (∏ x ∈ Finset.range k, (m + x + 1)) * (m + k + 1) * m.choose n := by
            ring

private def bala4912PNum (p d B : ℕ) : ℕ :=
  ∏ q ∈ Finset.range B, ∏ r ∈ Finset.Ico 1 p, (p * (d + q) + r)

private def bala4912PDen (p B : ℕ) : ℕ :=
  ∏ q ∈ Finset.range B, ∏ r ∈ Finset.Ico 1 p, (p * q + r)

private lemma bala4912_prod_range_split (p a : ℕ) (hp : 0 < p) :
    (∏ i ∈ Finset.range p, (p * a + i + 1)) =
      (p * (a + 1)) * (∏ r ∈ Finset.Ico 1 p, (p * a + r)) := by
  have h1 : (∏ i ∈ Finset.range p, (p * a + i + 1)) =
      ∏ r ∈ Finset.Ico 1 (p + 1), (p * a + r) := by
    apply Finset.prod_bij (fun i _ => i + 1)
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Ico]
      omega
    · intro i₁ _ i₂ _ h; omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; ring
  rw [h1, Finset.prod_Ico_succ_top hp]
  ring

private lemma bala4912_pden_mul_choose (p d B : ℕ) (hp : 0 < p) :
    bala4912PDen p B * (p * (d + B)).choose (p * B) =
      bala4912PNum p d B * (d + B).choose B := by
  induction B with
  | zero => simp [bala4912PDen, bala4912PNum]
  | succ B ih =>
    unfold bala4912PDen bala4912PNum
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    change (bala4912PDen p B * ∏ r ∈ Finset.Ico 1 p, (p * B + r)) *
        (p * (d + (B + 1))).choose (p * (B + 1)) =
      (bala4912PNum p d B * ∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r)) *
        (d + (B + 1)).choose (B + 1)
    have hdesc := bala4912_choose_mul_desc (p * (d + B)) (p * B) p
    have h_eq1 : p * (d + B) + p = p * (d + (B + 1)) := by ring
    have h_eq2 : p * B + p = p * (B + 1) := by ring
    rw [h_eq1, h_eq2, bala4912_prod_range_split p B hp, bala4912_prod_range_split p (d + B) hp] at hdesc
    have hstep : (B + 1) * (d + (B + 1)).choose (B + 1) = (d + B + 1) * (d + B).choose B := by
      have h := Nat.add_one_mul_choose_eq (d + B) B
      rw [← Nat.add_assoc]
      linarith
    have hmul : (p * (B + 1)) *
        ((bala4912PDen p B * ∏ r ∈ Finset.Ico 1 p, (p * B + r)) *
          (p * (d + (B + 1))).choose (p * (B + 1))) =
        (p * (B + 1)) *
        ((bala4912PNum p d B * ∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r)) *
          (d + (B + 1)).choose (B + 1)) := by
      calc
        (p * (B + 1)) *
            ((bala4912PDen p B * ∏ r ∈ Finset.Ico 1 p, (p * B + r)) *
              (p * (d + (B + 1))).choose (p * (B + 1)))
            = bala4912PDen p B *
              ((p * (B + 1) * ∏ r ∈ Finset.Ico 1 p, (p * B + r)) *
                (p * (d + (B + 1))).choose (p * (B + 1))) := by ring
        _ = bala4912PDen p B *
              ((p * (d + B + 1) * ∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r)) *
                (p * (d + B)).choose (p * B)) := by rw [hdesc]
        _ = (p * (∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r))) *
              ((d + B + 1) * (bala4912PDen p B * (p * (d + B)).choose (p * B))) := by ring
        _ = (p * (∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r))) *
              ((d + B + 1) * (bala4912PNum p d B * (d + B).choose B)) := by rw [ih]
        _ = (p * (bala4912PNum p d B * ∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r))) *
              ((d + B + 1) * (d + B).choose B) := by ring
        _ = (p * (bala4912PNum p d B * ∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r))) *
              ((B + 1) * (d + (B + 1)).choose (B + 1)) := by rw [← hstep]
        _ = (p * (B + 1)) *
              ((bala4912PNum p d B * ∏ r ∈ Finset.Ico 1 p, (p * (d + B) + r)) *
                (d + (B + 1)).choose (B + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma bala4912_coprime_pden (p B : ℕ) (hp : p.Prime) :
    Nat.Coprime p (bala4912PDen p B) := by
  unfold bala4912PDen
  apply Nat.Coprime.prod_right
  intro q _
  apply Nat.Coprime.prod_right
  intro r hr
  simp only [Finset.mem_Ico] at hr
  have hcr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.1 hr.2)
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p q)).mp hdvd
  exact (hp.coprime_iff_not_dvd.mp hcr) h1

private lemma bala4912_zmod_prod_eq_of_dvd {N : ℕ} {α : Type*} (s : Finset α)
    (f g : α → ℕ) (h : ∀ x ∈ s, ((f x : ℕ) : ZMod N) = ((g x : ℕ) : ZMod N)) :
    ((∏ x ∈ s, f x : ℕ) : ZMod N) = ((∏ x ∈ s, g x : ℕ) : ZMod N) := by
  push_cast
  exact Finset.prod_congr rfl h

private lemma bala4912_pnum_sub_pden_dvd_pd (p d B : ℕ) :
    ((p * d : ℕ) : ℤ) ∣ (bala4912PNum p d B : ℤ) - (bala4912PDen p B : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  unfold bala4912PNum bala4912PDen
  apply bala4912_zmod_prod_eq_of_dvd
  intro q _
  apply bala4912_zmod_prod_eq_of_dvd
  intro r _
  have hEq : p * (d + q) + r = (p * d) + (p * q + r) := by ring
  rw [hEq, Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma bala4912_choose_cong_top (p r m k' : ℕ) (hp : p.Prime) (hr : 1 ≤ r)
    (hk' : k' ≤ p ^ (r - 1) * m) :
    ((p ^ r : ℕ) : ℤ) ∣
      (((p ^ r * m).choose (p * k') : ℕ) : ℤ) - (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) := by
  set d := p ^ (r - 1) * m - k' with hd_def
  have hA : d + k' = p ^ (r - 1) * m := Nat.sub_add_cancel hk'
  have hpA : p * (d + k') = p ^ r * m := by
    rw [hA]
    have hpow : p * p ^ (r - 1) = p ^ r := by
      cases r with
      | zero => omega
      | succ r' => simp [pow_succ']
    calc p * (p ^ (r - 1) * m) = (p * p ^ (r - 1)) * m := by ring
      _ = p ^ r * m := by rw [hpow]
  have hid := bala4912_pden_mul_choose p d k' hp.pos
  rw [hpA, hA] at hid
  have hidZ : (bala4912PDen p k' : ℤ) *
      ((((p ^ r * m).choose (p * k') : ℕ) : ℤ) - (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ)) =
      ((bala4912PNum p d k' : ℤ) - (bala4912PDen p k' : ℤ)) *
        (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) := by
    have h1 : (bala4912PDen p k' : ℤ) * (((p ^ r * m).choose (p * k') : ℕ) : ℤ) =
        (bala4912PNum p d k' : ℤ) * (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) := by
      exact_mod_cast hid
    linarith
  have hdvd1 : ((p * d : ℕ) : ℤ) ∣ (bala4912PNum p d k' : ℤ) - (bala4912PDen p k' : ℤ) :=
    bala4912_pnum_sub_pden_dvd_pd p d k'
  have hdvd2 : ((p ^ r : ℕ) : ℤ) ∣
      ((p * d : ℕ) : ℤ) * (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · simp [hd0]
    · have hchoose : d * (d + k').choose k' = (d + k') * (d - 1 + k').choose k' := by
        have h := Nat.add_one_mul_choose_eq (d - 1 + k') (d - 1)
        have h1 : d - 1 + k' + 1 = d + k' := by omega
        have h2 : d - 1 + 1 = d := by omega
        rw [h1, h2] at h
        have hsym1 : (d + k').choose d = (d + k').choose k' := by
          rw [← Nat.choose_symm_add]
        have hsym2 : (d - 1 + k').choose (d - 1) = (d - 1 + k').choose k' := by
          rw [← Nat.choose_symm_add]
        rw [hsym1, hsym2] at h
        linarith
      have hmul : (p * d) * (p ^ (r - 1) * m).choose k' =
          p ^ r * (m * (d - 1 + k').choose k') := by
        calc
          (p * d) * (p ^ (r - 1) * m).choose k'
              = p * (d * (d + k').choose k') := by rw [hA]; ring
          _ = p * ((d + k') * (d - 1 + k').choose k') := by rw [hchoose]
          _ = (p * (d + k')) * (d - 1 + k').choose k' := by ring
          _ = p ^ r * (m * (d - 1 + k').choose k') := by rw [hpA]; ring
      have hmulZ : ((p * d : ℕ) : ℤ) * (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) =
          ((p ^ r : ℕ) : ℤ) * ((m * (d - 1 + k').choose k' : ℕ) : ℤ) := by
        exact_mod_cast hmul
      exact ⟨((m * (d - 1 + k').choose k' : ℕ) : ℤ), hmulZ⟩
  have hdvdProd : ((p ^ r : ℕ) : ℤ) ∣
      (bala4912PDen p k' : ℤ) *
        ((((p ^ r * m).choose (p * k') : ℕ) : ℤ) - (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ)) := by
    rw [hidZ]
    rcases hdvd1 with ⟨t, ht⟩
    rw [ht]
    calc
      ((p ^ r : ℕ) : ℤ) ∣ ((p * d : ℕ) : ℤ) * (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) := hdvd2
      _ ∣ ((p * d : ℕ) : ℤ) * t * (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ) := ⟨t, by ring⟩
  have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) (bala4912PDen p k' : ℤ) :=
    (Nat.Coprime.pow_left r (bala4912_coprime_pden p k' hp)).isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvdProd

private lemma bala4912_block_prod_eq (p v d s : ℕ) (hp : 0 < p) :
    ((∏ q ∈ Finset.range (p ^ v), ∏ r ∈ Finset.Ico 1 p,
        (p * (d + (s * p ^ v + q)) + r) : ℕ) : ZMod (p ^ (v + 1))) =
      ((∏ q ∈ Finset.range (p ^ v), ∏ r ∈ Finset.Ico 1 p,
        (p * (s * p ^ v + q) + r) : ℕ) : ZMod (p ^ (v + 1))) := by
  have hpv : 0 < p ^ v := pow_pos hp v
  rw [Nat.cast_prod, Nat.cast_prod]
  apply Finset.prod_bij (fun q _ => (q + d) % p ^ v)
  · intro q _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hpv)
  · intro q₁ hq₁ q₂ hq₂ hmod
    simp only [Finset.mem_range] at hq₁ hq₂
    have h2 : q₁ ≡ q₂ [MOD p ^ v] := Nat.ModEq.add_right_cancel' d hmod
    exact Nat.ModEq.eq_of_lt_of_lt h2 hq₁ hq₂
  · intro y hy
    simp only [Finset.mem_range] at hy
    refine ⟨(y + p ^ v - d % p ^ v) % p ^ v, Finset.mem_range.mpr (Nat.mod_lt _ hpv), ?_⟩
    have hdm : d % p ^ v < p ^ v := Nat.mod_lt d hpv
    have hmod1 : ((y + p ^ v - d % p ^ v) % p ^ v + d) % p ^ v =
        ((y + p ^ v - d % p ^ v) + d % p ^ v) % p ^ v := by
      rw [Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [hmod1]
    have hsub : y + p ^ v - d % p ^ v + d % p ^ v = y + p ^ v := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · intro q _
    rw [Nat.cast_prod, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro r _
    have hEq : q + d = p ^ v * ((q + d) / p ^ v) + (q + d) % p ^ v :=
      (Nat.div_add_mod (q + d) (p ^ v)).symm
    have hstep : p * (d + (s * p ^ v + q)) + r =
        p ^ (v + 1) * ((q + d) / p ^ v) + (p * (s * p ^ v + (q + d) % p ^ v) + r) := by
      rw [pow_succ']
      have h1 : d + q = (q + d) % p ^ v + p ^ v * ((q + d) / p ^ v) := by omega
      calc
        p * (d + (s * p ^ v + q)) + r = p * (s * p ^ v + (d + q)) + r := by ring
        _ = p * (s * p ^ v + ((q + d) % p ^ v + p ^ v * ((q + d) / p ^ v))) + r := by rw [h1]
        _ = p * p ^ v * ((q + d) / p ^ v) + (p * (s * p ^ v + (q + d) % p ^ v) + r) := by ring
    rw [hstep, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private lemma bala4912_pnum_sub_pden_dvd_pow (p d B v : ℕ) (hp : 0 < p) (hdiv : p ^ v ∣ B) :
    ((p ^ (v + 1) : ℕ) : ℤ) ∣ (bala4912PNum p d B : ℤ) - (bala4912PDen p B : ℤ) := by
  rcases hdiv with ⟨t, rfl⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  unfold bala4912PNum bala4912PDen
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : p ^ v * (t + 1) = p ^ v * t + p ^ v := by ring
    rw [hsplit]
    have hrange : ∀ (f : ℕ → ℕ),
        (∏ q ∈ Finset.range (p ^ v * t + p ^ v), f q) =
          (∏ q ∈ Finset.range (p ^ v * t), f q) *
            (∏ q ∈ Finset.range (p ^ v), f (t * p ^ v + q)) := by
      intro f
      rw [Finset.prod_range_add]
      congr 1
      apply Finset.prod_congr rfl
      intro q _
      ring_nf
    rw [hrange, hrange, Nat.cast_mul, Nat.cast_mul, ih, bala4912_block_prod_eq p v d t hp]

private lemma bala4912_choose_cong_bot (p d B v : ℕ) (hp : p.Prime) (hdiv : p ^ v ∣ B) :
    ((p ^ (v + 1) : ℕ) : ℤ) ∣
      (((p * (d + B)).choose (p * B) : ℕ) : ℤ) - (((d + B).choose B : ℕ) : ℤ) := by
  have hid := bala4912_pden_mul_choose p d B hp.pos
  have hidZ : (bala4912PDen p B : ℤ) *
      ((((p * (d + B)).choose (p * B) : ℕ) : ℤ) - (((d + B).choose B : ℕ) : ℤ)) =
      ((bala4912PNum p d B : ℤ) - (bala4912PDen p B : ℤ)) * (((d + B).choose B : ℕ) : ℤ) := by
    have h1 : (bala4912PDen p B : ℤ) * (((p * (d + B)).choose (p * B) : ℕ) : ℤ) =
        (bala4912PNum p d B : ℤ) * (((d + B).choose B : ℕ) : ℤ) := by
      exact_mod_cast hid
    linarith
  have hdvd : ((p ^ (v + 1) : ℕ) : ℤ) ∣
      (bala4912PDen p B : ℤ) *
        ((((p * (d + B)).choose (p * B) : ℕ) : ℤ) - (((d + B).choose B : ℕ) : ℤ)) := by
    rw [hidZ]
    exact dvd_mul_of_dvd_left (bala4912_pnum_sub_pden_dvd_pow p d B v hp.pos hdiv) _
  have hcop : IsCoprime ((p ^ (v + 1) : ℕ) : ℤ) (bala4912PDen p B : ℤ) :=
    (Nat.Coprime.pow_left (v + 1) (bala4912_coprime_pden p B hp)).isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma bala4912_dvd_prod_sub_prod {α : Type*} (s : Finset α) (M : ℤ)
    (f g : α → ℤ) (h : ∀ x ∈ s, M ∣ f x - g x) :
    M ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' : M ∣ f a - g a := h a (Finset.mem_insert_self a s)
    have hs' : M ∣ (∏ x ∈ s, f x) - (∏ x ∈ s, g x) :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hsplit : f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) =
        (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ha' _) (dvd_mul_of_dvd_right hs' _)

private lemma bala4912_choose_dvd_pow_sub (p r m k : ℕ) (hp : p.Prime)
    (hk : 0 < k) (hk_le : k ≤ p ^ r * m) :
    p ^ (r - k.factorization p) ∣ (p ^ r * m).choose k := by
  set v := k.factorization p with hv_def
  by_cases hvr : r ≤ v
  · have : r - v = 0 := Nat.sub_eq_zero_of_le hvr
    rw [this, pow_zero]; exact one_dvd _
  · have hlt : v < r := by omega
    have hchoose : k * (p ^ r * m).choose k = (p ^ r * m) * (p ^ r * m - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (p ^ r * m - 1) (k - 1)
      have h1 : p ^ r * m - 1 + 1 = p ^ r * m := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at h
      linarith
    have hpow_dvd_k : p ^ v ∣ k := Nat.ordProj_dvd k p
    rcases hpow_dvd_k with ⟨u, hu⟩
    have hcop_pu : Nat.Coprime p u := by
      rw [hp.coprime_iff_not_dvd]
      intro hpu
      rcases hpu with ⟨w, hw⟩
      have h1 : p ^ (v + 1) ∣ k := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
      have h2 : v + 1 ≤ k.factorization p :=
        (hp.pow_dvd_iff_le_factorization hk.ne').mp h1
      omega
    have hpow_eq : p ^ r = p ^ v * p ^ (r - v) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    have hmul : p ^ v * (u * (p ^ r * m).choose k) =
        p ^ v * (p ^ (r - v) * (m * (p ^ r * m - 1).choose (k - 1))) := by
      calc
        p ^ v * (u * (p ^ r * m).choose k) = k * (p ^ r * m).choose k := by rw [hu]; ring
        _ = (p ^ r * m) * (p ^ r * m - 1).choose (k - 1) := hchoose
        _ = p ^ v * (p ^ (r - v) * (m * (p ^ r * m - 1).choose (k - 1))) := by rw [hpow_eq]; ring
    have hcancel : u * (p ^ r * m).choose k =
        p ^ (r - v) * (m * (p ^ r * m - 1).choose (k - 1)) :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos v) hmul
    have hdvd : p ^ (r - v) ∣ u * (p ^ r * m).choose k := ⟨_, hcancel⟩
    exact (Nat.Coprime.pow_left (r - v) hcop_pu).dvd_of_dvd_mul_left hdvd

private lemma bala4912_gauss_congruence (p r m : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ((p ^ r : ℕ) : ℤ) ∣ (bala4912A (p ^ r * m) : ℤ) - (bala4912A (p ^ (r - 1) * m) : ℤ) := by
  unfold bala4912A
  set n := p ^ r * m
  set n' := p ^ (r - 1) * m
  have hn_eq : p * n' = n := by
    have hpow : p * p ^ (r - 1) = p ^ r := by
      cases r with
      | zero => omega
      | succ r' => simp [pow_succ']
    calc p * n' = (p * p ^ (r - 1)) * m := by ring
      _ = p ^ r * m := by rw [hpow]
  have hsplit : (∑ k ∈ Finset.range (n + 1), (bala4912Term n k : ℤ)) =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k), (bala4912Term n k : ℤ)) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ p ∣ k), (bala4912Term n k : ℤ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hmult : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k), (bala4912Term n k : ℤ)) =
      ∑ k' ∈ Finset.range (n' + 1), (bala4912Term n (p * k') : ℤ) := by
    symm
    apply Finset.sum_bij (fun k' _ => p * k')
    · intro k' hk'
      simp only [Finset.mem_range] at hk'
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_right p k'⟩
      have : p * k' ≤ p * n' := Nat.mul_le_mul_left p (by omega)
      omega
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨k', rfl⟩
      refine ⟨k', Finset.mem_range.mpr ?_, rfl⟩
      have : p * k' ≤ p * n' := by omega
      have := Nat.le_of_mul_le_mul_left this hp.pos
      omega
    · intro k' _; rfl
  change ((p ^ r : ℕ) : ℤ) ∣
    ((∑ k ∈ Finset.range (n + 1), bala4912Term n k : ℕ) : ℤ) -
      ((∑ k' ∈ Finset.range (n' + 1), bala4912Term n' k' : ℕ) : ℤ)
  push_cast
  rw [hsplit, hmult]
  have hrearr : (∑ k' ∈ Finset.range (n' + 1), (bala4912Term n (p * k') : ℤ)) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ p ∣ k), (bala4912Term n k : ℤ)) -
      (∑ k' ∈ Finset.range (n' + 1), (bala4912Term n' k' : ℤ)) =
      (∑ k' ∈ Finset.range (n' + 1), ((bala4912Term n (p * k') : ℤ) - (bala4912Term n' k' : ℤ))) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ p ∣ k), (bala4912Term n k : ℤ)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrearr]
  apply dvd_add
  · apply Finset.dvd_sum
    intro k' hk'
    simp only [Finset.mem_range] at hk'
    rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
    · simp [bala4912Term]
    · set v := k'.factorization p
      have hterm_eq : ∀ (N K : ℕ), (bala4912Term N K : ℤ) =
          ((N.choose K : ℕ) : ℤ) *
            ∏ j ∈ Finset.Ico 1 6, (((N + j * K).choose K : ℕ) : ℤ) := by
        intro N K
        unfold bala4912Term
        push_cast
        have h0 : Finset.range 6 = insert 0 (Finset.Ico 1 6) := by decide
        rw [h0, Finset.prod_insert (by decide)]
        simp
      rw [hterm_eq n (p * k'), hterm_eq n' k']
      set c1 : ℤ := ((n.choose (p * k') : ℕ) : ℤ)
      set c2 : ℤ := ((n'.choose k' : ℕ) : ℤ)
      set P1 : ℤ := ∏ j ∈ Finset.Ico 1 6, (((n + j * (p * k')).choose (p * k') : ℕ) : ℤ)
      set P2 : ℤ := ∏ j ∈ Finset.Ico 1 6, (((n' + j * k').choose k' : ℕ) : ℤ)
      have hdiff : c1 * P1 - c2 * P2 = (c1 - c2) * P1 + c2 * (P1 - P2) := by ring
      rw [hdiff]
      apply dvd_add
      · apply dvd_mul_of_dvd_left
        exact bala4912_choose_cong_top p r m k' hp hr (by omega)
      · have hP : ((p ^ (v + 1) : ℕ) : ℤ) ∣ P1 - P2 := by
          apply bala4912_dvd_prod_sub_prod
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have harg : n + j * (p * k') = p * ((n' + (j - 1) * k') + k') := by
            have : (j - 1) * k' + k' = j * k' := by
              cases j with
              | zero => omega
              | succ j' => simp [Nat.add_mul]
            calc n + j * (p * k') = p * n' + p * (j * k') := by rw [← hn_eq]; ring
              _ = p * (n' + j * k') := by ring
              _ = p * ((n' + (j - 1) * k') + k') := by rw [← this]; ring
          have harg2 : n' + j * k' = (n' + (j - 1) * k') + k' := by
            cases j with
            | zero => omega
            | succ j' => simp [Nat.add_mul]; ring
          rw [harg, harg2]
          exact bala4912_choose_cong_bot p (n' + (j - 1) * k') k' v hp (Nat.ordProj_dvd k' p)
        have hc2 : ((p ^ (r - 1 - v) : ℕ) : ℤ) ∣ c2 := by
          change ((p ^ (r - 1 - k'.factorization p) : ℕ) : ℤ) ∣ (((p ^ (r - 1) * m).choose k' : ℕ) : ℤ)
          exact_mod_cast bala4912_choose_dvd_pow_sub p (r - 1) m k' hp hk'_pos (by omega)
        have hmul_dvd : ((p ^ (r - 1 - v) : ℕ) : ℤ) * ((p ^ (v + 1) : ℕ) : ℤ) ∣ c2 * (P1 - P2) :=
          mul_dvd_mul hc2 hP
        have hpow_le : r ≤ (r - 1 - v) + (v + 1) := by omega
        have hpow_dvd : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ (r - 1 - v) : ℕ) : ℤ) * ((p ^ (v + 1) : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add]
          exact_mod_cast Nat.pow_dvd_pow p hpow_le
        exact dvd_trans hpow_dvd hmul_dvd
  · apply Finset.dvd_sum
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exfalso; exact hk.2 (dvd_zero p)
      · exact hpos
    have hfac0 : k.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hk.2
    have hdvd0 : p ^ r ∣ n.choose k := by
      have h := bala4912_choose_dvd_pow_sub p r m k hp hk_pos (by omega)
      rw [hfac0, Nat.sub_zero] at h
      exact h
    have hdvdTerm : p ^ r ∣ bala4912Term n k := by
      unfold bala4912Term
      have h0 : Finset.range 6 = insert 0 (Finset.Ico 1 6) := by decide
      rw [h0, Finset.prod_insert (by decide)]
      simp only [zero_mul, add_zero]
      exact dvd_mul_of_dvd_left hdvd0 _
    exact_mod_cast hdvdTerm

-- Step 2: Mobius inversion and divisibility by n

private def bala4912F (n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (bala4912A x.2 : ℤ)

private lemma bala4912_prime_pow_dvd_F (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    ((p ^ (n.factorization p) : ℕ) : ℤ) ∣ bala4912F n := by
  set r := n.factorization p
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · rw [hr0, pow_zero]; simp
  · have hpr : p ^ r ∣ n := Nat.ordProj_dvd n p
    rcases hpr with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · simp at hu; omega
      · exact hpos
    have hcop_pu : Nat.Coprime p u := by
      rw [hp.coprime_iff_not_dvd]
      intro hpu
      rcases hpu with ⟨w, hw⟩
      have h1 : p ^ (r + 1) ∣ n := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
      have h2 : r + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp h1
      omega
    unfold bala4912F
    have hsum1 : (∑ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℤ) * (bala4912A x.2 : ℤ)) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (bala4912A d : ℤ) := by
      apply Finset.sum_bij (fun x _ => x.2)
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by linarith [hx.1]⟩, hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
        have hx2pos : 0 < x₁.2 := by
          rcases Nat.eq_zero_or_pos x₁.2 with h0 | hp2
          · rw [h0, mul_zero] at hx₁; exact absurd hx₁.1.symm hx₁.2
          · exact hp2
        have h1 : x₁.1 * x₁.2 = x₂.1 * x₁.2 := by rw [hx₁.1, ← hx₂.1, h]
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right hx2pos h1) h
      · intro d hd
        rw [Nat.mem_divisors] at hd
        refine ⟨(n / d, d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hd.1, hd.2⟩, rfl⟩
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        have hx2pos : 0 < x.2 := by
          rcases Nat.eq_zero_or_pos x.2 with h0 | hp2
          · rw [h0, mul_zero] at hx; exact absurd hx.1.symm hx.2
          · exact hp2
        rw [← hx.1, Nat.mul_div_cancel _ hx2pos]
    have hsum2 : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (bala4912A d : ℤ)) =
        ∑ e ∈ u.divisors, ∑ t ∈ Finset.range (r + 1),
          (ArithmeticFunction.moebius (p ^ (r - t) * (u / e)) : ℤ) * (bala4912A (p ^ t * e) : ℤ) := by
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_bij (fun (et : ℕ × ℕ) _ => p ^ et.2 * et.1)
      · intro et het
        simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at het
        rw [Nat.mem_divisors]
        refine ⟨?_, hn.ne'⟩
        rw [hu]
        exact mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) het.1.1
      · intro et₁ het₁ et₂ het₂ heq
        simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at het₁ het₂
        have he1_pos : 0 < et₁.1 := Nat.pos_of_dvd_of_pos het₁.1.1 hu_pos
        have he2_pos : 0 < et₂.1 := Nat.pos_of_dvd_of_pos het₂.1.1 hu_pos
        have hcop1 : Nat.Coprime p et₁.1 := hcop_pu.coprime_dvd_right het₁.1.1
        have hcop2 : Nat.Coprime p et₂.1 := hcop_pu.coprime_dvd_right het₂.1.1
        have hf1 : (p ^ et₁.2 * et₁.1).factorization p = et₁.2 := by
          rw [Nat.factorization_mul (pow_pos hp.pos _).ne' he1_pos.ne', Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop1), add_zero]
        have hf2 : (p ^ et₂.2 * et₂.1).factorization p = et₂.2 := by
          rw [Nat.factorization_mul (pow_pos hp.pos _).ne' he2_pos.ne', Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop2), add_zero]
        have ht : et₁.2 = et₂.2 := by rw [← hf1, heq, hf2]
        have he : et₁.1 = et₂.1 := by
          rw [ht] at heq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq
        exact Prod.ext he ht
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hn
        set t := d.factorization p
        have ht_le : t ≤ r := by
          have := Nat.factorization_le_iff_dvd hd_pos.ne' hn.ne' |>.mpr hd.1 p
          exact this
        have hpt : p ^ t ∣ d := Nat.ordProj_dvd d p
        rcases hpt with ⟨e, he⟩
        have hcop_pe : Nat.Coprime p e := by
          rw [hp.coprime_iff_not_dvd]
          intro hpe
          rcases hpe with ⟨w, hw⟩
          have h1 : p ^ (t + 1) ∣ d := ⟨w, by rw [he, hw, pow_succ]; ring⟩
          have h2 : t + 1 ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp h1
          omega
        have he_dvd_u : e ∣ u := by
          have hd_n : e ∣ p ^ r * u := by
            rw [← hu]
            exact dvd_trans ⟨p ^ t, by rw [he]; ring⟩ hd.1
          exact (Nat.Coprime.pow_left r hcop_pe).symm.dvd_of_dvd_mul_left hd_n
        refine ⟨(e, t), ?_, he.symm⟩
        simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
        exact ⟨⟨he_dvd_u, hu_pos.ne'⟩, by omega⟩
      · intro et het
        simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_range] at het
        have he_pos : 0 < et.1 := Nat.pos_of_dvd_of_pos het.1.1 hu_pos
        have hdiv : n / (p ^ et.2 * et.1) = p ^ (r - et.2) * (u / et.1) := by
          apply Nat.div_eq_of_eq_mul_right (mul_pos (pow_pos hp.pos _) he_pos)
          calc
            n = p ^ r * u := hu
            _ = (p ^ et.2 * p ^ (r - et.2)) * (et.1 * (u / et.1)) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega), Nat.mul_div_cancel' het.1.1]
            _ = (p ^ et.2 * et.1) * (p ^ (r - et.2) * (u / et.1)) := by ring
        rw [hdiv]
    rw [hsum1, hsum2]
    apply Finset.dvd_sum
    intro e he
    rw [Nat.mem_divisors] at he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1 hu_pos
    have hcop_ue : Nat.Coprime p (u / e) := hcop_pu.coprime_dvd_right (Nat.div_dvd_of_dvd he.1)
    have hinner : (∑ t ∈ Finset.range (r + 1),
        (ArithmeticFunction.moebius (p ^ (r - t) * (u / e)) : ℤ) * (bala4912A (p ^ t * e) : ℤ)) =
        (ArithmeticFunction.moebius (u / e) : ℤ) *
          ((bala4912A (p ^ r * e) : ℤ) - (bala4912A (p ^ (r - 1) * e) : ℤ)) := by
      have hsplit1 : Finset.range (r + 1) = insert r (Finset.range r) := by
        rw [Finset.range_add_one]
      rw [hsplit1, Finset.sum_insert Finset.notMem_range_self]
      have hr1 : r = (r - 1) + 1 := by omega
      have hsplit2 : Finset.range r = insert (r - 1) (Finset.range (r - 1)) := by
        conv_lhs => rw [hr1]
        rw [Finset.range_add_one]
      rw [hsplit2, Finset.sum_insert Finset.notMem_range_self]
      have hzero : (∑ t ∈ Finset.range (r - 1),
          (ArithmeticFunction.moebius (p ^ (r - t) * (u / e)) : ℤ) * (bala4912A (p ^ t * e) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        simp only [Finset.mem_range] at ht
        have hcop_t : Nat.Coprime (p ^ (r - t)) (u / e) := Nat.Coprime.pow_left _ hcop_ue
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_t]
        have hsq : ¬ Squarefree (p ^ (r - t)) := by
          intro hsf
          have h2 : p * p ∣ p ^ (r - t) := by
            rw [← sq]
            exact Nat.pow_dvd_pow p (by omega)
          exact hp.not_isUnit (hsf p h2)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
      rw [hzero, add_zero]
      have hcop1 : Nat.Coprime (p ^ (r - (r - 1))) (u / e) := Nat.Coprime.pow_left _ hcop_ue
      have hsub1 : r - (r - 1) = 1 := by omega
      rw [Nat.sub_self, pow_zero, one_mul, hsub1, pow_one,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by simpa [hsub1] using hcop1),
          ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [hinner]
    exact dvd_mul_of_dvd_right (bala4912_gauss_congruence p r e hp hrpos he_pos) _

private lemma bala4912_dvd_F (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ bala4912F n := by
  have hprod : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  conv_lhs => rw [← hprod, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq').mpr hpq)).isCoprime
  · intro p hp
    exact bala4912_prime_pow_dvd_F n p hn (Nat.prime_of_mem_primeFactors hp)

private def bala4912C (m : ℕ) : ℤ :=
  bala4912F m / (m : ℤ)

private lemma bala4912_mul_C (m : ℕ) (hm : 0 < m) : (m : ℤ) * bala4912C m = bala4912F m := by
  unfold bala4912C
  exact Int.mul_ediv_cancel' (bala4912_dvd_F m hm)

private lemma bala4912_sum_divisors_C (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d : ℤ) * bala4912C d = (bala4912A n : ℤ) := by
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (d : ℤ) * bala4912C d) (g := fun d => (bala4912A d : ℤ))).mpr
  apply hmob _ n hn
  intro k hk
  rw [bala4912_mul_C k hk]
  rfl

-- Step 3: Finite Euler product in PowerSeries Z

private noncomputable def bala4912Geom (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => if m ∣ k then (1 : ℤ) else 0)

private lemma bala4912_one_sub_X_pow_mul_geom (m : ℕ) (hm : 0 < m) :
    (1 - PowerSeries.X ^ m) * bala4912Geom m = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  unfold bala4912Geom
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hkm : m ≤ k
  · rw [if_pos hkm, PowerSeries.coeff_mk]
    have hkpos : k ≠ 0 := by omega
    rw [if_neg hkpos]
    have hdvd : m ∣ k - m ↔ m ∣ k := by
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t + 1, by rw [mul_add, mul_one]; omega⟩
      · rintro ⟨t, ht⟩
        cases t with
        | zero => omega
        | succ t' => exact ⟨t', by rw [mul_add, mul_one] at ht; omega⟩
    by_cases h : m ∣ k
    · rw [if_pos h, if_pos (hdvd.mpr h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (hdvd.mp h'))]; ring
  · rw [if_neg hkm, sub_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [if_neg hkpos.ne']
      have hndvd : ¬ m ∣ k := Nat.not_dvd_of_pos_of_lt hkpos (by omega)
      rw [if_neg hndvd]

private lemma bala4912_deriv_X_pow (m : ℕ) (hm : 0 < m) :
    PowerSeries.derivative ((PowerSeries.X : PowerSeries ℤ) ^ m) =
      (m : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (m - 1) := by
  rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, zsmul_eq_mul]
  simp

private lemma bala4912_deriv_geom (m : ℕ) (hm : 0 < m) :
    PowerSeries.derivative (bala4912Geom m) =
      ((m : ℤ) • ((PowerSeries.X : PowerSeries ℤ) ^ (m - 1) * bala4912Geom m)) * bala4912Geom m := by
  have h1 := bala4912_one_sub_X_pow_mul_geom m hm
  have hd : PowerSeries.derivative ((1 - PowerSeries.X ^ m) * bala4912Geom m) = 0 := by
    rw [h1, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, zero_sub, bala4912_deriv_X_pow m hm] at hd
  have hd2 : (1 - PowerSeries.X ^ m) * PowerSeries.derivative (bala4912Geom m) =
      ((m : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (m - 1)) * bala4912Geom m := by
    simp only [smul_eq_mul] at hd
    linear_combination hd
  calc
    PowerSeries.derivative (bala4912Geom m)
        = (bala4912Geom m * (1 - PowerSeries.X ^ m)) * PowerSeries.derivative (bala4912Geom m) := by
          rw [mul_comm (bala4912Geom m), h1, one_mul]
    _ = bala4912Geom m * ((1 - PowerSeries.X ^ m) * PowerSeries.derivative (bala4912Geom m)) := by
          ring
    _ = bala4912Geom m * (((m : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ (m - 1)) * bala4912Geom m) := by
          rw [hd2]
    _ = ((m : ℤ) • ((PowerSeries.X : PowerSeries ℤ) ^ (m - 1) * bala4912Geom m)) * bala4912Geom m := by
          simp only [zsmul_eq_mul]; ring

private noncomputable def bala4912Factor (m : ℕ) : PowerSeries ℤ :=
  if 0 ≤ bala4912C m then
    (bala4912Geom m) ^ (bala4912C m).toNat
  else
    (1 - PowerSeries.X ^ m) ^ (-bala4912C m).toNat

private noncomputable def bala4912LogTerm (m : ℕ) : PowerSeries ℤ :=
  ((m : ℤ) * bala4912C m) • ((PowerSeries.X : PowerSeries ℤ) ^ (m - 1) * bala4912Geom m)

private lemma bala4912_deriv_factor (m : ℕ) (hm : 0 < m) :
    PowerSeries.derivative (bala4912Factor m) = bala4912LogTerm m * bala4912Factor m := by
  unfold bala4912Factor bala4912LogTerm
  by_cases hpos : 0 ≤ bala4912C m
  · simp only [ite_true, hpos]
    rw [PowerSeries.derivative_pow, bala4912_deriv_geom m hm]
    have hk : (((bala4912C m).toNat : ℕ) : ℤ) = bala4912C m := Int.toNat_of_nonneg hpos
    generalize (bala4912C m).toNat = k at hk ⊢
    cases k with
    | zero =>
      rw [← hk]
      simp
    | succ k' =>
      rw [Nat.add_sub_cancel, ← hk]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, pow_succ']
      ring
  · simp only [ite_false, hpos]
    rw [PowerSeries.derivative_pow, map_sub, Derivation.map_one_eq_zero, zero_sub, bala4912_deriv_X_pow m hm]
    have hk : (((-bala4912C m).toNat : ℕ) : ℤ) = -bala4912C m := Int.toNat_of_nonneg (by omega)
    generalize (-bala4912C m).toNat = k at hk ⊢
    cases k with
    | zero =>
      have hc0 : bala4912C m = 0 := by omega
      simp [hc0]
    | succ k' =>
      rw [Nat.add_sub_cancel]
      have h1 := bala4912_one_sub_X_pow_mul_geom m hm
      have hkc : bala4912C m = -((k' + 1 : ℕ) : ℤ) := by omega
      rw [hkc]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      calc
        ((k' + 1 : ℕ) : PowerSeries ℤ) * (1 - PowerSeries.X ^ m) ^ k' *
            -(((m : ℕ) : PowerSeries ℤ) * PowerSeries.X ^ (m - 1))
            = -(((m : ℕ) : PowerSeries ℤ) * ((k' + 1 : ℕ) : PowerSeries ℤ)) * PowerSeries.X ^ (m - 1) *
                ((1 - PowerSeries.X ^ m) ^ k' * ((1 - PowerSeries.X ^ m) * bala4912Geom m)) := by
              rw [h1, mul_one]; ring
        _ = ((m : ℕ) : PowerSeries ℤ) * -((k' + 1 : ℕ) : PowerSeries ℤ) *
              (PowerSeries.X ^ (m - 1) * bala4912Geom m) * (1 - PowerSeries.X ^ m) ^ (k' + 1) := by
              rw [pow_succ]; ring

private noncomputable def bala4912P (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 N, bala4912Factor m

private lemma bala4912_deriv_P (N : ℕ) :
    PowerSeries.derivative (bala4912P N) =
      (∑ m ∈ Finset.Icc 1 N, bala4912LogTerm m) * bala4912P N := by
  induction N with
  | zero =>
    unfold bala4912P
    simp
  | succ N ih =>
    unfold bala4912P
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.prod_insert hnotmem, Finset.sum_insert hnotmem]
    change PowerSeries.derivative (bala4912Factor (N + 1) * bala4912P N) =
      (bala4912LogTerm (N + 1) + ∑ m ∈ Finset.Icc 1 N, bala4912LogTerm m) *
        (bala4912Factor (N + 1) * bala4912P N)
    rw [Derivation.leibniz, bala4912_deriv_factor (N + 1) (by omega), ih]
    simp only [smul_eq_mul]
    ring

private lemma bala4912_coeff_geom_lt (m k : ℕ) (hk : k < m) :
    PowerSeries.coeff k (bala4912Geom m) = if k = 0 then 1 else 0 := by
  unfold bala4912Geom
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rw [if_neg hkpos.ne', if_neg (Nat.not_dvd_of_pos_of_lt hkpos hk)]

private lemma bala4912_coeff_one_sub_X_pow_lt (m k : ℕ) (hk : k < m) :
    PowerSeries.coeff k (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) = if k = 0 then 1 else 0 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have hne : k ≠ m := by omega
  simp [hne]

private lemma bala4912_coeff_mul_eq_of_unit {f g : PowerSeries ℤ} {M : ℕ}
    (hf : ∀ k < M, PowerSeries.coeff k f = if k = 0 then 1 else 0)
    (hg : ∀ k < M, PowerSeries.coeff k g = if k = 0 then 1 else 0) :
    ∀ k < M, PowerSeries.coeff k (f * g) = if k = 0 then 1 else 0 := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [hf 0 hk, hg 0 hk]
  · rw [if_neg hkpos.ne']
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := by omega
      rw [hg p.2 (by omega), if_neg hp2, mul_zero]
    · rw [hf p.1 (by omega), if_neg hp1, zero_mul]

private lemma bala4912_coeff_pow_lt {f : PowerSeries ℤ} {M : ℕ}
    (hf : ∀ k < M, PowerSeries.coeff k f = if k = 0 then 1 else 0) (e : ℕ) :
    ∀ k < M, PowerSeries.coeff k (f ^ e) = if k = 0 then 1 else 0 := by
  induction e with
  | zero =>
    intro k _
    rw [pow_zero, PowerSeries.coeff_one]
  | succ e ih =>
    rw [pow_succ]
    exact bala4912_coeff_mul_eq_of_unit ih hf

private lemma bala4912_coeff_factor_lt (m k : ℕ) (hk : k < m) :
    PowerSeries.coeff k (bala4912Factor m) = if k = 0 then 1 else 0 := by
  unfold bala4912Factor
  by_cases hpos : 0 ≤ bala4912C m
  · simp only [ite_true, hpos]
    exact bala4912_coeff_pow_lt (bala4912_coeff_geom_lt m) _ k hk
  · simp only [ite_false, hpos]
    exact bala4912_coeff_pow_lt (bala4912_coeff_one_sub_X_pow_lt m) _ k hk

private lemma bala4912_coeff_P_succ (N k : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k (bala4912P (N + 1)) = PowerSeries.coeff k (bala4912P N) := by
  unfold bala4912P
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  change PowerSeries.coeff k (bala4912Factor (N + 1) * bala4912P N) = PowerSeries.coeff k (bala4912P N)
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (0, k)]
  · rw [bala4912_coeff_factor_lt (N + 1) 0 (by omega), if_pos rfl, one_mul]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext h0 (by omega)
    rw [bala4912_coeff_factor_lt (N + 1) p.1 (by omega), if_neg hp1, zero_mul]
  · intro hnot
    exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))

private lemma bala4912_coeff_P_eq (k N : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k (bala4912P N) = PowerSeries.coeff k (bala4912P k) := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [bala4912_coeff_P_succ N k (by omega), ih (by omega)]

private lemma bala4912_coeff_logSum (n k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (∑ m ∈ Finset.Icc 1 (n + 1), bala4912LogTerm m) =
      (bala4912A (k + 1) : ℤ) := by
  rw [map_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 (n + 1),
      PowerSeries.coeff k (bala4912LogTerm m) =
        if m ∣ (k + 1) then (m : ℤ) * bala4912C m else 0 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    unfold bala4912LogTerm bala4912Geom
    rw [map_zsmul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : m - 1 ≤ k
    · rw [if_pos hle, PowerSeries.coeff_mk]
      have hdvd : m ∣ k - (m - 1) ↔ m ∣ k + 1 := by
        have heq : k - (m - 1) + m = k + 1 := by omega
        constructor
        · rintro ⟨t, ht⟩; exact ⟨t + 1, by linarith⟩
        · rintro ⟨t, ht⟩
          cases t with
          | zero => omega
          | succ t' => exact ⟨t', by rw [mul_add, mul_one] at ht; omega⟩
      by_cases h : m ∣ k + 1
      · rw [if_pos (hdvd.mpr h), if_pos h, zsmul_eq_mul, mul_one]; simp
      · rw [if_neg (fun h' => h (hdvd.mp h')), if_neg h, smul_zero]
    · rw [if_neg hle, smul_zero]
      have hndvd : ¬ m ∣ k + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [if_neg hndvd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 (n + 1)).filter (fun m => m ∣ k + 1) = (k + 1).divisors := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hm_le : m ≤ k + 1 := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hm_pos, by omega⟩, hdvd⟩
  rw [hfilt]
  exact bala4912_sum_divisors_C (k + 1) (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n => PowerSeries.coeff n (bala4912P n), ?_, ?_⟩
  · unfold bala4912P
    simp
  · intro n
    have hderiv := congr_arg (PowerSeries.coeff n) (bala4912_deriv_P (n + 1))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hderiv
    have hlhs : ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) (bala4912P (n + 1)) =
        PowerSeries.coeff (n + 1) (bala4912P (n + 1)) * ((n : ℤ) + 1) := by
      push_cast; ring
    rw [hlhs, hderiv]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (∑ m ∈ Finset.Icc 1 (n + 1), bala4912LogTerm m) *
        PowerSeries.coeff j (bala4912P (n + 1)))]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [bala4912_coeff_logSum n k (by omega), bala4912_coeff_P_eq (n - k) (n + 1) (by omega)]
    rfl
