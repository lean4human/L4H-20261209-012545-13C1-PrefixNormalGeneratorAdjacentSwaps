import Target

open PrefixNormalAdjacentSwaps

private theorem count_insert (ones : Finset ℕ) (a start len : ℕ) (ha : a ∉ ones) :
    count (insert a ones) start len =
      count ones start len + if start ≤ a ∧ a < start + len then 1 else 0 := by
  by_cases hw : a ∈ Finset.Ico start (start + len)
  · have hi : insert a ones ∩ Finset.Ico start (start + len) =
        insert a (ones ∩ Finset.Ico start (start + len)) := by
      ext i
      by_cases he : i = a
      · subst i
        simp [hw]
      · simp [he]
    simp [count, hi, Finset.card_insert_of_notMem, ha, Finset.mem_Ico.mp hw]
  · have hi : insert a ones ∩ Finset.Ico start (start + len) =
        ones ∩ Finset.Ico start (start + len) := by
      ext i
      by_cases he : i = a
      · subst i
        simp [hw]
      · simp [he]
    simpa [count, hi, Finset.mem_Ico] using hw

private theorem middle_failure_iff (n : ℕ) (tail : Finset ℕ) (a b : ℕ)
    (hab : a ≠ b) (ha : a ∉ tail) (hb : b ∉ tail)
    (hbefore : PrefixNormal n (insert a (insert b tail)))
    (hfirst : PrefixNormal n (insert b tail)) (hafter : PrefixNormal n tail) :
    (¬ PrefixNormal n (insert a tail)) ↔
      b < a ∧ ObstructingFactor n (insert a (insert b tail)) a b := by
  have ha' : a ∉ insert b tail := by simp [hab, ha]
  constructor
  · intro h
    simp only [PrefixNormal, not_forall, not_le] at h
    obtain ⟨start, len, hbound, hbad⟩ := h
    have h₀ := hbefore start len hbound
    have h₁ := hfirst start len hbound
    have h₂ := hafter start len hbound
    suffices hw : b < a ∧ (start ≤ a ∧ a < start + len) ∧
        ¬ (start ≤ b ∧ b < start + len) ∧ b < len ∧ len ≤ a ∧
        count (insert a (insert b tail)) 0 len ≤ count (insert a (insert b tail)) start len by
      exact ⟨hw.1, start, len, hbound, hw.2⟩
    simp only [count_insert _ a _ _ ha', count_insert _ a _ _ ha,
      count_insert _ b _ _ hb, Nat.zero_le, Nat.zero_add, true_and] at h₀ h₁ hbad ⊢
    -- Only inclusion of the two positions can change a factor or prefix count.
    by_cases hwa : start ≤ a ∧ a < start + len <;>
      by_cases hwb : start ≤ b ∧ b < start + len <;>
      by_cases hpa : a < len <;>
      by_cases hpb : b < len <;>
      simp only [hwa, hwb, hpa, hpb, not_false_eq_true, true_and, ite_true, ite_false]
        at h₀ h₁ hbad ⊢ <;> omega
  · rintro ⟨_, start, len, hbound, hwa, hwb, hpb, hlen, hcount⟩ hnew
    have hpa : ¬ a < len := Nat.not_lt.mpr hlen
    have h := hnew start len hbound
    simp only [count_insert _ a _ _ ha', count_insert _ a _ _ ha,
      count_insert _ b _ _ hb, Nat.zero_le, Nat.zero_add, true_and,
      hwa, hwb, hpa, hpb, ite_true, ite_false] at hcount h
    omega

private theorem swap_iff_middle (n : ℕ) (x y : List ℕ) (a b : ℕ)
    (h : Generator n (x ++ a :: b :: y)) :
    Generator n (x ++ b :: a :: y) ↔ PrefixNormal n (a :: y).toFinset := by
  have hperm : (x ++ b :: a :: y).Perm (x ++ a :: b :: y) :=
    (List.Perm.swap a b y).append_left x
  have hlength : x.length + 2 + y.length = n := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.1.length_eq
  have hdrop : x.drop (x.length + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
  constructor
  · intro hswap
    simpa [List.drop_append, hdrop] using hswap.2 (x.length + 1) (by omega)
  · intro hmiddle
    refine ⟨hperm.trans h.1, ?_⟩
    intro t ht
    by_cases htx : t ≤ x.length
    · have hs : ((x ++ b :: a :: y).drop t).toFinset =
          ((x ++ a :: b :: y).drop t).toFinset := by
        simp [List.drop_append, Nat.sub_eq_zero_of_le htx, Finset.insert_comm]
      rw [hs]
      exact h.2 t ht
    · by_cases hm : t = x.length + 1
      · subst t
        simpa [List.drop_append, hdrop] using hmiddle
      · have htwo : 2 ≤ t - x.length := by omega
        have hdrop' : x.drop t = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hs : (x ++ b :: a :: y).drop t = (x ++ a :: b :: y).drop t := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htwo
          simp [List.drop_append, hdrop', hk, List.drop_succ_cons, Nat.add_comm]
        rw [hs]
        exact h.2 t ht

theorem wishpool_solution : wishpool_target_prop := by
  intro n x y a b h
  have hlength : x.length + 2 + y.length = n := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.1.length_eq
  have hnodup := (List.nodup_append.mp (h.1.nodup_iff.mpr List.nodup_range)).2.1
  have hdistinct : a ≠ b ∧ a ∉ y := by
    simpa using (List.nodup_cons.mp hnodup).1
  have ha : a ∉ y.toFinset := by simpa using hdistinct.2
  have hb : b ∉ y.toFinset := by
    simpa using (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
  have hdrop₁ : x.drop (x.length + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
  have hdrop₂ : x.drop (x.length + 2) = [] := List.drop_eq_nil_iff.mpr (by omega)
  have hbefore : PrefixNormal n (insert a (insert b y.toFinset)) := by
    simpa using h.2 x.length (by omega)
  have hfirst : PrefixNormal n (insert b y.toFinset) := by
    simpa [List.drop_append, hdrop₁] using h.2 (x.length + 1) (by omega)
  have hafter : PrefixNormal n y.toFinset := by
    have hsub : x.length + 2 - x.length = 2 := by omega
    simpa [List.drop_append, hdrop₂, hsub] using h.2 (x.length + 2) (by omega)
  rw [swap_iff_middle n x y a b h]
  simpa using middle_failure_iff n y.toFinset a b hdistinct.1 ha hb hbefore hfirst hafter
