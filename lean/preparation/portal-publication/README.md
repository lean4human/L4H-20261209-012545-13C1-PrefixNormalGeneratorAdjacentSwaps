# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which adjacent swaps preserve prefix-normal word chain generators?

## Original statement

    Let $\sigma=xab y$ be a prefix-normal word chain generator of length $n$, where $a,b$ are adjacent entries in its flip order, and set $\sigma'=xba y$. Let $w$ be the word obtained after the flips in $x$, before either of the two exchanged flips. Show that $\sigma'$ fails to be a prefix-normal word chain generator if and only if $a>b$ and $w$ has a factor occurrence of length $\ell$ that contains position $a$, omits position $b$, satisfies $b\le\ell<a$, and contains at least as many ones as the prefix of $w$ of length $\ell$. Thus every ascending pair can be swapped, and a descending pair can be swapped exactly when this obstruction is absent.

## Source or original work

    Duncan Adamson, Moritz Dudey, Pamela Fleischmann and Annika Huch, Word Chain Generators for Prefix Normal Words, arXiv:2508.19619v1 (2025), §3, second question before Figure 4 (p. 9), answered by Lemmas 17–18 and Theorem 20 (pp. 9–12).

## Definitions and assumptions

    The entries of $\sigma$ form a permutation of $1,\ldots,n$. Its chain starts with $1^n$ and flips the entries of $\sigma$ from one to zero in order. Every one of the $n+1$ words is prefix normal, meaning that every contiguous factor has at most as many ones as the equally long prefix. The positions in the factor condition refer to the occurrence in $w$.
