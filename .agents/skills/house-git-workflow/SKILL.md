---
name: house-git-workflow
description: "House rules for commits. Use when committing, branching or writing pull request text: ticket-prefixed imperative subjects instead of Conventional Commits, one logical change per commit, separated churn."
---

# Commit in the house style

## Subjects

- Read the last 20 non-merge subjects and the branch name before writing a message.
- Follow the repository's [commit subject rules](../../../AGENTS.md#commit-subjects)
  even when recent subjects omit the prefix. Check the highest numbered subject
  with `git log --all --no-merges --format=%s | grep -E '^MATH-[0-9]+ ' | sort -Vr | head -1`.
- Title pull and merge requests like a commit subject, because squash merges use the title as the subject.
- Use Conventional Commit prefixes such as `feat(scope):` only where the repository contract adopts them.
- Keep the subject short and specific, without a trailing period; put the reason, trade-offs and validation in body paragraphs when needed.

## Granularity

- Commit one logical change at a time, buildable and with passing tests.
- Keep mechanical changes (formatting, renames, regenerated files, lockfiles) apart from semantic ones where practical, and explain generated or lockfile changes.
- Stage only the files that belong to the change.
- Verify the repository root, current branch, effective author and committer, existing index and authorized scope before staging. Stop on identity mismatch without changing configuration.
- Run `git diff --check` and `git diff --cached --check` and review the staged diff for unrelated churn, generated files, secrets and scope creep.

## Branches and reviews

- Keep the agreed checkout and branch. Verify authorization before creating or switching branches or adding worktrees. Parallelism grants no permission. For authorized branches follow local naming.
- Give each worktree its own local database, Compose project and server ports; never apply a branch's migrations to a database that another worktree uses.
- Recover from ordinary build or test failures without destructive Git commands.
- In a pull or merge request, state the purpose, validation results and related issues. Include relevant visual evidence when available and authorized for sharing.
