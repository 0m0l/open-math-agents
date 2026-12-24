"use client";
import { Component, type ReactNode } from "react";

/** One part of a page that fails does not take the rest with it: `instead` is shown in its place. */
export default class Otherwise extends Component<{ children: ReactNode; instead: ReactNode }, { failed: boolean }> {
  state = { failed: false };
  static getDerivedStateFromError() { return { failed: true }; }
  render() { return this.state.failed ? this.props.instead : this.props.children; }
}
