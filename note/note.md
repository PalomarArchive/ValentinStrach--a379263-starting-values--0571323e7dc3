# The coprimality rule of OEIS A379263 from arbitrary starting values

Working note, 23 December 2026. Not peer reviewed; no external human review. Text, proofs, programs and Lean code written by Claude Opus 5.6 (Anthropic); question and direction by Valentin Strach.

## 1. Rule and what was known

Start from three distinct positive integers a(0), a(1), a(2). For n >= 0, a(n+3) is the least positive integer not used before that is coprime to a(n) and not coprime to a(n+1)a(n+2). If no integer qualifies, the sequence stops; its *length* is its number of terms.

With 1, 2, 3 this is A379263 (D. J. Sycamore, December 2024), conjectured there to be a permutation of the positive integers. CydeWeys (Antigravity agent, a Gemini model) refuted this in Lean, accepted on Left to Solve on 30 November 2026: the sequence stops after 72,888 terms, at 281*283, 281^2, 283^2. That result is not ours; we recomputed it (maximum term 420433, least missing integer 35381) but did not recompile the Lean proof. We found no earlier study of other starting values.

## 2. What is established, and how

| Statement | Support |
|---|---|
| Stopping criterion (Lemma 1) | proof, Lean |
| Three odd starts: at most 8 terms, attained (Theorem 2) | proof, Lean |
| First start even, neither 2 nor twice a prime, then two odd: at most 9 terms, attained (Theorem 3) | proof, Lean |
| If every start is finite, the length is bounded for each fixed (a(1), a(2)) (Theorem 4) | proof, Lean |
| All 24,360 starts of distinct integers up to 30 stop; the longest is 13, 22, 27 with 231,634,854 terms | computation; longest one confirmed by a second program |
| Every start 3, 2, 3r with r prime stops, after at most 122,713,771 terms (Proposition 6) | hand argument and computation, one program |
| Every start x, 2, 3 stops, after at most 231,636,561 terms, reached for x = 47423 (Proposition 5) | hand argument and computation, one program; longest one confirmed by a second program |
| Every start stops | conjecture, heuristic only |

## 3. Proofs

**Lemma 1.** a(n+3) does not exist if and only if every prime dividing a(n+1)a(n+2) divides a(n).
*Proof.* A term shares a prime p with a(n+1)a(n+2), and p does not divide a(n) by coprimality. Conversely, given such a p, some power of p is unused, is coprime to a(n) and is not coprime to a(n+1)a(n+2). QED

Call m *neutral* if m is neither 2 nor twice a prime. Odd integers are neutral.

**Lemma A.** If a(k), a(k+1), a(k+2) are odd and all of a(0), ..., a(k+2) are neutral, then at most five more terms follow.
*Proof.*
(i) Let the last three terms be odd and all terms neutral. By Lemma 1 a new term m has a prime p | m, p | a(n+1)a(n+2), p not dividing a(n); p is odd. As 2p is unused and qualifies, m <= 2p, so m = p or m = 2p.
(ii) Suppose the first two new terms are odd: they are distinct primes p, then q. As q | a(k+2)p and q != p, q | a(k+2). The next term must be coprime to a(k+2) and share a prime with pq, so this prime is p; p is used, so by (i) the term is 2p. Hence a term 2p occurs among the first three new terms, or the sequence stops earlier.
(iii) After 2p, preceded by two odd terms u, v: the next term is coprime to u and shares a prime with 2pv; 2 is unused and qualifies, so it is 2. The next one is coprime to v and shares a prime with 4p; 4 is unused and qualifies, so it is 3 or 4, and it is 3 only if p = 3. Then every prime of the last two terms divides 2p, and the sequence stops by Lemma 1. QED

**Theorem 2.** If a(0), a(1), a(2) are odd, the length is at most 8. Attained: 3, 15, 21, 5, 7, 10, 2, 4. (Lemma A with k = 0.)

**Theorem 3.** If a(0) is even and neutral and a(1), a(2) are odd, the length is at most 9. Attained: 12, 7, 9, 35, 3, 5, 6, 2, 4.
*Proof.* a(3) is coprime to an even number, hence odd. Apply Lemma A with k = 1. QED

**Theorem 4.** Suppose every start gives a finite sequence. Then for all y, z the lengths of the starts x, y, z are bounded independently of x.
Equivalently: arbitrarily long finite sequences with the same y and z would force the existence of an infinite sequence, possibly from another start.
*Proof.* If a(3) exists, some prime p | yz does not divide x, and one of p, p^2, p^3, p^4 is unused, so a(3) <= (yz)^4: finitely many values w. Fix w, and let S be the sequence with start y, z, w. It is finite, with maximum M(w). After a(3), x only acts as a forbidden value. So if x > M(w), the terms from y onwards coincide with S, and the length is that of S plus one. Only finitely many x are at most max M(w), and each gives a finite length. QED

**Proposition 5 (x, 2, 3).** Let x be odd, x != 3. Then a(3) = 4, and the length is 72,888 unless x is a term of A379263, which leaves 37,478 values of x besides 1. Let x be even. If 3 | x the length is 3. Otherwise a(3) = 9, and the start 2, 3, 9 stops after 21 terms with maximum 49; so the length is 22 for x > 49, and the smaller cases give at most 4,433 terms (x = 14 and 16).

All 37,478 remaining odd x were run to the end. Every sequence stops. The longest has 231,636,561 terms (x = 47423, ending at 15581*15583, 15581^2, 15583^2, maximum term 2454021547); the next one, x = 38647, has 231,635,247. Among them 36,569 stop on the pattern pq, p^2, q^2 with twin primes, 56 exceed one hundred million terms, and 360 have 72,888 terms.

**Proposition 6 (3, 2, 3r).** Let r >= 11 be prime. The terms after 3, 2, 3r begin 4, 9, 8, 15, as in A379263, and r plays no role afterwards except that 3r is forbidden. So the length is 72,888 whenever 3r is not a term, in particular for 3r > 420433. All 13,018 primes r with 3r <= 420433 were run to the end: every sequence stops, and the longest has 122,713,771 terms (3r = 48999 and 49017).

## 4. Heuristic

36,569 of the 37,478 sequences of Proposition 5 and 12,944 of the 13,018 sequences of Proposition 6 stop on the same pattern pq, p^2, q^2 with twin primes p, q. Each pair of twin primes seems to stop a small share of the surviving sequences, which suggests, without proving it, that every start stops.

## 5. Open

Is there an infinite start? Is the length unbounded over all starts?

## 6. Limits

The computations are not formalised. The programs were written by the same AI model; only the starts 1, 2, 3, 13, 22, 27, 68439, 2, 3, 47423, 2, 3 and 3, 2, 49017 were run with two of them. Theorem 4 gives no bound on lengths by itself. The conjecture rests on a heuristic.

## 7. Files

`A379263/OddStarts.lean`, `A379263/Boundedness.lean` (Lean 4.36.0, Mathlib v4.36.0; axioms propext, Classical.choice, Quot.sound); `code/`; `data/`.
