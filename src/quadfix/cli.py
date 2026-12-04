"""CLI layer for quadfix: delegates to quadfix.acl.main."""

from __future__ import annotations

from quadfix.acl import main as _acl_main


def main(argv: list[str] | None = None) -> int:
    """Main CLI entry point. Delegates to quadfix.acl.main which dispatches
    analyze / prove / demo / file shorthand."""
    return _acl_main(argv)


if __name__ == "__main__":
    raise SystemExit(main())
